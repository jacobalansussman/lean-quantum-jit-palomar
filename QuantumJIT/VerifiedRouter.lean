module

public import QuantumJIT.Permuted
public import QuantumJIT.Pauli

@[expose] public section

/-!
  QuantumJIT.VerifiedRouter: a breadth-first qubit router with a proof of
  correctness, a SWAP-count lower bound that the router meets for one gate, and
  a light-cone lower bound for Pauli masks.

  Core Lean 4 only (no Mathlib, no `sorry`, no `native_decide`, standard axioms only).

  Main results:
    1. Layer-by-layer breadth-first search `bfsPath` on an undirected coupling
       graph `liveEdges : List (Fin n × Fin n)`:
       - `bfsPath_sound_and_shortest`: a returned path is a valid walk with
         distinct vertices whose length is the graph distance (`IsGraphDist`).
       - `bfsPath_complete`: the search succeeds whenever a walk exists.
    2. Whole-circuit permutation-tracking router `routeCircuit`, for any edge
       list, any initial layout `σ₀ : QPerm n` and any `PCircuit`:
       - `routeCircuit_complete`: it succeeds when the graph is connected.
       - `routeCircuit_sound`, `routeCircuit_sound_placed`: output amplitudes
         agree with the input circuit up to the returned permutation, for every
         `PhaseModel` and input state.
       - `routeCircuit_hardwareValid`: every emitted two-qubit gate is on a
         listed coupler.
       - `routeCircuit_cost_bound`: on a graph of diameter at most `D ≥ 1`, at
         most `3 * D - 2` two-qubit gates are emitted per input two-qubit gate.
         The router is greedy; this is a worst-case bound, not an optimality
         statement for whole circuits.
    3. SWAP count for one gate from a fixed layout:
       - `swaps_lower_bound`: a hardware-valid SWAP list that makes two distinct
         qubits at distance `d` adjacent has at least `d - 1` entries.
       - `routeGate_cx_optimal`: for `CX`, `routeGate` emits a hardware-valid
         SWAP list of exactly `d - 1` entries followed by one `CX`, hence
         `3 * d - 2` two-qubit gates. The comparison is among strategies that
         move qubits by SWAPs and then apply the gate.
    4. Light cone for unsigned Pauli masks (via `QuantumJIT.Pauli`):
       - `clifford_lightcone_lower_bound`: for a hardware-valid circuit in the
         `Gate` syntax, if `conjCircuit` takes a Pauli supported on site `a` to
         one with support on site `b` at distance `d`, the circuit has at least
         `d` two-qubit gates. This concerns the mask update `conjCircuit` and a
         fixed site `b`. No theorem here relates `conjCircuit` to `evalPCircuit`
         or to `routeCircuit`, and the bound does not apply to an implementation
         that is correct only up to an output permutation.
-/

namespace QuantumJIT

/-! ## 1. Coupling Graph, Walks, and Exact Graph Distance -/

/-- Undirected coupler membership check matching `pGateHardwareValid`. -/
def isLiveEdge {n : Nat} (liveEdges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  liveEdges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

theorem isLiveEdge_symm {n : Nat} (liveEdges : List (Fin n × Fin n)) (u v : Fin n) :
    isLiveEdge liveEdges u v = isLiveEdge liveEdges v u := by
  unfold isLiveEdge
  induction liveEdges with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.any_cons, ih]
    cases (e.1 == u) <;> cases (e.2 == v) <;> cases (e.1 == v) <;> cases (e.2 == u) <;> rfl

theorem isLiveEdge_of_mem {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n}
    (h : (u, v) ∈ liveEdges) : isLiveEdge liveEdges u v = true := by
  unfold isLiveEdge
  induction liveEdges with
  | nil => cases h
  | cons e rest ih =>
    simp only [List.any_cons, Bool.or_eq_true]
    cases h with
    | head =>
      left; left
      simp
    | tail _ hmem =>
      right; exact ih hmem

theorem isLiveEdge_of_mem_rev {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n}
    (h : (v, u) ∈ liveEdges) : isLiveEdge liveEdges u v = true := by
  rw [isLiveEdge_symm]
  exact isLiveEdge_of_mem h

theorem exists_mem_of_isLiveEdge {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n}
    (h : isLiveEdge liveEdges u v = true) :
    (u, v) ∈ liveEdges ∨ (v, u) ∈ liveEdges := by
  unfold isLiveEdge at h
  induction liveEdges with
  | nil => simp at h
  | cons e rest ih =>
    simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | hrest
    · rcases e with ⟨x, y⟩; simp only at h1 h2; subst h1; subst h2
      exact Or.inl (List.Mem.head _)
    · rcases e with ⟨x, y⟩; simp only at h1 h2; subst h1; subst h2
      exact Or.inr (List.Mem.head _)
    · rcases ih hrest with h1 | h2
      · exact Or.inl (List.Mem.tail _ h1)
      · exact Or.inr (List.Mem.tail _ h2)

/-- An undirected walk of length `k` from `u` to `v` using live couplers with distinct endpoints. -/
inductive Walk {n : Nat} (liveEdges : List (Fin n × Fin n)) : Fin n → Fin n → Nat → Prop where
  | nil (u : Fin n) : Walk liveEdges u u 0
  | cons {u w v : Fin n} {k : Nat}
      (hne : u ≠ w)
      (hedge : isLiveEdge liveEdges u w = true)
      (rest : Walk liveEdges w v k) :
      Walk liveEdges u v (k + 1)

theorem Walk.eq_of_zero {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n}
    (h : Walk liveEdges u v 0) : u = v := by
  cases h; rfl

theorem Walk.trans {n : Nat} {liveEdges : List (Fin n × Fin n)} {u w v : Fin n} {k1 k2 : Nat}
    (h1 : Walk liveEdges u w k1) (h2 : Walk liveEdges w v k2) :
    Walk liveEdges u v (k1 + k2) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hne hedge _ ih =>
    rw [Nat.succ_add]
    exact Walk.cons hne hedge (ih h2)

theorem Walk.symm {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n} {k : Nat}
    (h : Walk liveEdges u v k) : Walk liveEdges v u k := by
  induction h with
  | nil _ => exact Walk.nil _
  | @cons a b c m hne hedge _ ih =>
    have hstep : Walk liveEdges b a 1 :=
      Walk.cons (Ne.symm hne) (by rw [isLiveEdge_symm]; exact hedge) (Walk.nil a)
    exact Walk.trans ih hstep

/-- Exact shortest-path distance `d` between `u` and `v` in `liveEdges`. -/
def IsGraphDist {n : Nat} (liveEdges : List (Fin n × Fin n)) (u v : Fin n) (d : Nat) : Prop :=
  Walk liveEdges u v d ∧ ∀ k, Walk liveEdges u v k → d ≤ k

/-- A coupling graph is connected if every pair of qubits is joined by a walk. -/
def Connected {n : Nat} (liveEdges : List (Fin n × Fin n)) : Prop :=
  ∀ u v : Fin n, ∃ k, Walk liveEdges u v k

/-- A coupling graph has diameter at most `D` if every pair is joined by a walk of length ≤ `D`. -/
def DiameterAtMost {n : Nat} (liveEdges : List (Fin n × Fin n)) (D : Nat) : Prop :=
  ∀ u v : Fin n, ∃ k, k ≤ D ∧ Walk liveEdges u v k

theorem IsGraphDist.unique {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n} {d1 d2 : Nat}
    (h1 : IsGraphDist liveEdges u v d1) (h2 : IsGraphDist liveEdges u v d2) : d1 = d2 :=
  Nat.le_antisymm (h1.2 d2 h2.1) (h2.2 d1 h1.1)

theorem IsGraphDist.symm {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n} {d : Nat}
    (h : IsGraphDist liveEdges u v d) : IsGraphDist liveEdges v u d :=
  ⟨h.1.symm, fun k hw => h.2 k hw.symm⟩

theorem IsGraphDist.pos_of_ne {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n} {d : Nat}
    (h : IsGraphDist liveEdges u v d) (hne : u ≠ v) : 1 ≤ d := by
  cases d with
  | zero => exact False.elim (hne h.1.eq_of_zero)
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

theorem IsGraphDist.exists_of_walk {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n} {k : Nat}
    (h : Walk liveEdges u v k) : ∃ d, d ≤ k ∧ IsGraphDist liveEdges u v d := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : ∃ j, j < m ∧ Walk liveEdges u v j
    · rcases hlt with ⟨j, hjm, hwj⟩
      rcases ih j hjm hwj with ⟨d, hdj, hd⟩
      exact ⟨d, Nat.le_trans hdj (Nat.le_of_lt hjm), hd⟩
    · refine ⟨m, Nat.le_refl m, h, ?_⟩
      intro j hwj
      by_cases hjm : j < m
      · exact False.elim (hlt ⟨j, hjm, hwj⟩)
      · exact Nat.le_of_not_lt hjm

/-! ## 2. Pigeonhole Bound on Distinct `Fin n` Lists (No Mathlib) -/

private theorem notIn_true_iff_not_mem {n : Nat} (x : Fin n) (xs : List (Fin n)) :
    notIn x xs = true ↔ x ∉ xs := by
  induction xs with
  | nil => simp [notIn]
  | cons y ys ih =>
    simp only [notIn, Bool.and_eq_true, bne_iff_ne, List.mem_cons, not_or]
    rw [ih]

private theorem notIn_false_iff_mem {n : Nat} (x : Fin n) (xs : List (Fin n)) :
    notIn x xs = false ↔ x ∈ xs := by
  cases h : notIn x xs
  · constructor
    · intro _
      by_cases hm : x ∈ xs
      · exact hm
      · have := (notIn_true_iff_not_mem x xs).mpr hm
        rw [h] at this; cases this
    · intro _; rfl
  · constructor
    · intro hc; cases hc
    · intro hm
      have := (notIn_true_iff_not_mem x xs).mp h
      exact False.elim (this hm)

private theorem allDistinct_append_singleton {n : Nat} {xs : List (Fin n)} {y : Fin n}
    (hxs : allDistinct xs = true) (hy : y ∉ xs) :
    allDistinct (xs ++ [y]) = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [allDistinct, Bool.and_eq_true] at hxs
    simp only [List.mem_cons, not_or] at hy
    simp only [List.cons_append, allDistinct, Bool.and_eq_true]
    constructor
    · rw [notIn_true_iff_not_mem]
      intro hm
      rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with h1 | h2
      · exact (notIn_true_iff_not_mem x rest).mp hxs.1 h1
      · exact hy.1 h2.symm
    · exact ih hxs.2 hy.2

/-- Erase the first occurrence of `x` from `ys`. -/
private def eraseOne {n : Nat} (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseOne x ys

private theorem eraseOne_length_lt {n : Nat} {x : Fin n} {ys : List (Fin n)} (hm : x ∈ ys) :
    (eraseOne x ys).length + 1 = ys.length := by
  induction ys with
  | nil => cases hm
  | cons y rest ih =>
    simp only [eraseOne]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hb : (y == x) = false := beq_false_of_ne hyx
      simp only [hb, Bool.false_eq_true, ite_false, List.length_cons]
      cases hm with
      | head => exact False.elim (hyx rfl)
      | tail _ hrest =>
        have h := ih hrest
        omega

private theorem mem_eraseOne {n : Nat} {x z : Fin n} {ys : List (Fin n)}
    (hxz : z ≠ x) (hm : z ∈ ys) : z ∈ eraseOne x ys := by
  induction ys with
  | nil => cases hm
  | cons y rest ih =>
    simp only [eraseOne]
    by_cases hyx : y = x
    · subst hyx
      simp only [beq_self_eq_true, ite_true]
      cases hm with
      | head => exact False.elim (hxz rfl)
      | tail _ hrest => exact hrest
    · have hb : (y == x) = false := beq_false_of_ne hyx
      simp only [hb, Bool.false_eq_true, ite_false]
      cases hm with
      | head => exact List.Mem.head _
      | tail _ hrest => exact List.Mem.tail _ (ih hrest)

private theorem distinct_length_le_superset {n : Nat} :
    ∀ (xs ys : List (Fin n)), allDistinct xs = true → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hdist, hsub => by
    simp only [allDistinct, Bool.and_eq_true] at hdist
    have hx : x ∈ ys := hsub x (List.Mem.head _)
    have hrest_sub : ∀ z ∈ rest, z ∈ eraseOne x ys := by
      intro z hz
      have hzx : z ≠ x := by
        intro heq; subst heq
        exact (notIn_true_iff_not_mem z rest).mp hdist.1 hz
      exact mem_eraseOne hzx (hsub z (List.Mem.tail _ hz))
    have ih := distinct_length_le_superset rest (eraseOne x ys) hdist.2 hrest_sub
    have hlen := eraseOne_length_lt hx
    simp only [List.length_cons]
    omega

/-- Auxiliary list of all `Fin n` values `0, 1, ..., k-1`. -/
private def finPrefix (n : Nat) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k + 1, hk => ⟨k, hk⟩ :: finPrefix n k (Nat.le_of_lt hk)

private theorem finPrefix_length (n : Nat) : ∀ (k : Nat) (hk : k ≤ n), (finPrefix n k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finPrefix, List.length_cons, finPrefix_length n k (Nat.le_of_lt hk)]

private theorem mem_finPrefix (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (x : Fin n), x.val < k → x ∈ finPrefix n k hk
  | 0, _, x, hlt => False.elim (Nat.not_lt_zero x.val hlt)
  | k + 1, hk, x, hlt => by
    simp only [finPrefix]
    by_cases h : x.val = k
    · have : x = ⟨k, hk⟩ := Fin.ext h
      subst this; exact List.Mem.head _
    · exact List.Mem.tail _ (mem_finPrefix n k (Nat.le_of_lt hk) x (by omega))

theorem allDistinct_length_le {n : Nat} (xs : List (Fin n)) (h : allDistinct xs = true) :
    xs.length ≤ n := by
  have hsub : ∀ x ∈ xs, x ∈ finPrefix n n (Nat.le_refl n) :=
    fun x _ => mem_finPrefix n n (Nat.le_refl n) x x.isLt
  have hle := distinct_length_le_superset xs (finPrefix n n (Nat.le_refl n)) h hsub
  rwa [finPrefix_length] at hle

/-! ### Shortest-walk length bound (`d < n`) -/

private theorem walk_split_on_mem {n : Nat} {liveEdges : List (Fin n × Fin n)} :
    ∀ {u v : Fin n} {k : Nat}, Walk liveEdges u v k →
      ∃ vs : List (Fin n), vs.length = k + 1 ∧
        (∀ x ∈ vs, ∃ a b, a + b = k ∧ Walk liveEdges u x a ∧ Walk liveEdges x v b) ∧
        (allDistinct vs = false → ∃ k', k' < k ∧ Walk liveEdges u v k')
  | u, _, 0, Walk.nil _ =>
    ⟨[u], rfl, fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact ⟨0, 0, rfl, Walk.nil x, Walk.nil x⟩,
     fun h => by simp [allDistinct, notIn] at h⟩
  | u, v, k + 1, Walk.cons hne hedge rest => by
    rcases walk_split_on_mem rest with ⟨vs, hlen, hsplit, hshort⟩
    refine ⟨u :: vs, by simp [hlen], ?_, ?_⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨0, k + 1, Nat.zero_add _, Walk.nil x, Walk.cons hne hedge rest⟩
      · rcases hsplit x hmem with ⟨a, b, hab, h1, h2⟩
        exact ⟨a + 1, b, by omega, Walk.cons hne hedge h1, h2⟩
    · intro hdup
      simp only [allDistinct, Bool.and_eq_false_iff] at hdup
      rcases hdup with hu_in | hvs_dup
      · have hmem : u ∈ vs := (notIn_false_iff_mem u vs).mp hu_in
        rcases hsplit u hmem with ⟨a, b, hab, _, h2⟩
        exact ⟨b, by omega, h2⟩
      · rcases hshort hvs_dup with ⟨k', hk', hw'⟩
        exact ⟨k' + 1, Nat.succ_lt_succ hk', Walk.cons hne hedge hw'⟩

theorem IsGraphDist.lt_n {n : Nat} {liveEdges : List (Fin n × Fin n)} {u v : Fin n} {d : Nat}
    (hd : IsGraphDist liveEdges u v d) : d < n := by
  rcases walk_split_on_mem hd.1 with ⟨vs, hlen, _, hshort⟩
  have hdist : allDistinct vs = true := by
    cases h : allDistinct vs
    · rcases hshort h with ⟨k', hk', hw'⟩
      have hle := hd.2 k' hw'
      omega
    · rfl
  have hle := allDistinct_length_le vs hdist
  omega

/-! ## 3. Constructive Layer-by-Layer BFS Shortest-Path Finder -/

/-- Valid simple walk represented as a vertex list `[src, ..., dst]` of `d + 1` vertices. -/
inductive ValidPath {n : Nat} (liveEdges : List (Fin n × Fin n)) : List (Fin n) → Prop where
  | single (a : Fin n) : ValidPath liveEdges [a]
  | cons {a b : Fin n} {rest : List (Fin n)}
      (hne : a ≠ b) (hedge : isLiveEdge liveEdges a b = true)
      (tail : ValidPath liveEdges (b :: rest)) :
      ValidPath liveEdges (a :: b :: rest)

theorem ValidPath.append_step {n : Nat} {liveEdges : List (Fin n × Fin n)}
    {p : List (Fin n)} {w y : Fin n}
    (hp : ValidPath liveEdges p) (hlast : p.getLast? = some w)
    (hne : w ≠ y) (hedge : isLiveEdge liveEdges w y = true) :
    ValidPath liveEdges (p ++ [y]) := by
  induction hp with
  | single a =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    exact ValidPath.cons hne hedge (ValidPath.single y)
  | @cons _ b rest h1 h2 _ ih =>
    simp only [List.cons_append]
    have hlast' : (b :: rest).getLast? = some w := by
      simpa [List.getLast?_cons_cons] using hlast
    exact ValidPath.cons h1 h2 (ih hlast')

theorem ValidPath.toWalk {n : Nat} {liveEdges : List (Fin n × Fin n)} :
    ∀ {p : List (Fin n)} {src dst : Fin n},
      ValidPath liveEdges p → p.head? = some src → p.getLast? = some dst →
      Walk liveEdges src dst (p.length - 1)
  | _, src, dst, ValidPath.single a, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact Walk.nil a
  | _, src, dst, @ValidPath.cons _ _ a b rest hne hedge hrest, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlast' : (b :: rest).getLast? = some dst := by
      simpa [List.getLast?_cons_cons] using hlast
    have hw := ValidPath.toWalk hrest rfl hlast'
    have hlen : (a :: b :: rest).length - 1 = ((b :: rest).length - 1) + 1 := by
      simp [List.length_cons]
    rw [hlen]
    exact Walk.cons hne hedge hw

/-- Collect unvisited neighbors of `w` from `edges` into `(visited, acc)`. -/
def bfsExpandVertex {n : Nat} (w : Fin n) (path : List (Fin n)) :
    List (Fin n × Fin n) → List (Fin n) → List (Fin n × List (Fin n)) →
    List (Fin n) × List (Fin n × List (Fin n))
  | [], visited, acc => (visited, acc)
  | (x, y) :: rest, visited, acc =>
    let (visited, acc) :=
      if x == w && y != w && notIn y visited then
        (y :: visited, (y, path ++ [y]) :: acc)
      else (visited, acc)
    let (visited, acc) :=
      if y == w && x != w && notIn x visited then
        (x :: visited, (x, path ++ [x]) :: acc)
      else (visited, acc)
    bfsExpandVertex w path rest visited acc

/-- Expand every `(w, path)` in the current BFS frontier against `liveEdges`. -/
def bfsExpandFrontier {n : Nat} (liveEdges : List (Fin n × Fin n)) :
    List (Fin n × List (Fin n)) → List (Fin n) → List (Fin n × List (Fin n)) →
    List (Fin n) × List (Fin n × List (Fin n))
  | [], visited, acc => (visited, acc)
  | (w, path) :: rest, visited, acc =>
    let (visited', acc') := bfsExpandVertex w path liveEdges visited acc
    bfsExpandFrontier liveEdges rest visited' acc'

/-- Look up `target` in the current BFS frontier. -/
def bfsFindTarget {n : Nat} (target : Fin n) : List (Fin n × List (Fin n)) → Option (List (Fin n))
  | [] => none
  | (w, path) :: rest => if w == target then some path else bfsFindTarget target rest

/-- Layer-by-layer BFS loop with explicit layer budget `fuel`. -/
def bfsLoop {n : Nat} (liveEdges : List (Fin n × Fin n)) (target : Fin n) :
    Nat → List (Fin n) → List (Fin n × List (Fin n)) → Option (List (Fin n))
  | 0, _, frontier => bfsFindTarget target frontier
  | fuel + 1, visited, frontier =>
    match bfsFindTarget target frontier with
    | some p => some p
    | none =>
      let (visited', nextFrontier) := bfsExpandFrontier liveEdges frontier visited []
      bfsLoop liveEdges target fuel visited' nextFrontier

/-- Constructive BFS shortest-path finder from `src` to `dst` on `liveEdges`. -/
def bfsPath {n : Nat} (liveEdges : List (Fin n × Fin n)) (src dst : Fin n) : Option (List (Fin n)) :=
  bfsLoop liveEdges dst n [src] [(src, [src])]

/-! ### BFS Invariants & Correctness Proofs -/

/-- Exact specification of a path in layer `d` of BFS from `src`. -/
private structure PathAtDepth {n : Nat} (liveEdges : List (Fin n × Fin n))
    (src w : Fin n) (d : Nat) (p : List (Fin n)) : Prop where
  valid    : ValidPath liveEdges p
  head_eq  : p.head? = some src
  last_eq  : p.getLast? = some w
  len_eq   : p.length = d + 1
  distinct : allDistinct p = true

private theorem bfsFindTarget_some {n : Nat} {target : Fin n}
    {frontier : List (Fin n × List (Fin n))} {p : List (Fin n)}
    (h : bfsFindTarget target frontier = some p) : (target, p) ∈ frontier := by
  induction frontier with
  | nil => simp [bfsFindTarget] at h
  | cons entry rest ih =>
    rcases entry with ⟨w, path⟩
    simp only [bfsFindTarget] at h
    by_cases hw : w = target
    · subst hw; simp at h; subst h; exact List.Mem.head _
    · have hb : (w == target) = false := beq_false_of_ne hw
      simp only [hb, Bool.false_eq_true, ite_false] at h
      exact List.Mem.tail _ (ih h)

private theorem bfsFindTarget_none {n : Nat} {target : Fin n}
    {frontier : List (Fin n × List (Fin n))}
    (h : bfsFindTarget target frontier = none) :
    ∀ p, (target, p) ∉ frontier := by
  induction frontier with
  | nil => intro p hm; cases hm
  | cons entry rest ih =>
    rcases entry with ⟨w, path⟩
    simp only [bfsFindTarget] at h
    by_cases hw : w = target
    · subst hw; simp at h
    · have hb : (w == target) = false := beq_false_of_ne hw
      simp only [hb, Bool.false_eq_true, ite_false] at h
      intro p hm
      cases hm with
      | head => exact hw rfl
      | tail _ hrest => exact ih h p hrest

/-- One-edge update helper for `bfsExpandVertex` proof cleanliness. -/
private theorem step_preserve {n : Nat} {liveEdges : List (Fin n × Fin n)}
    {src w y : Fin n} {d : Nat} {path : List (Fin n)}
    {visited : List (Fin n)} {acc : List (Fin n × List (Fin n))}
    (hpath : PathAtDepth liveEdges src w d path)
    (hpath_vis : ∀ x ∈ path, x ∈ visited)
    (hne : w ≠ y)
    (hedge : isLiveEdge liveEdges w y = true)
    (hy_not : notIn y visited = true) :
    let visited' := y :: visited
    let acc' := (y, path ++ [y]) :: acc
    (∀ x ∈ visited, x ∈ visited') ∧
    (∀ e ∈ acc, e ∈ acc') ∧
    y ∈ visited' ∧
    (∀ z ∈ visited', z ∈ visited ∨ Walk liveEdges src z (d + 1)) ∧
    PathAtDepth liveEdges src y (d + 1) (path ++ [y]) ∧
    (∀ x ∈ path ++ [y], x ∈ visited') := by
  have hy_not_mem : y ∉ visited := (notIn_true_iff_not_mem y visited).mp hy_not
  have hy_not_path : y ∉ path := fun hm => hy_not_mem (hpath_vis y hm)
  have hvalid' : ValidPath liveEdges (path ++ [y]) :=
    hpath.valid.append_step hpath.last_eq hne hedge
  have hhead' : (path ++ [y]).head? = some src := by
    cases h : path with
    | nil => rw [h] at hpath; cases hpath.valid
    | cons a as =>
      have ha : a = src := by
        have hh := hpath.head_eq
        rw [h] at hh; simp at hh; exact hh
      subst ha; rfl
  have hlast' : (path ++ [y]).getLast? = some y := by
    simp [List.getLast?_append]
  have hlen' : (path ++ [y]).length = (d + 1) + 1 := by
    simp [List.length_append, hpath.len_eq]
  have hdist' : allDistinct (path ++ [y]) = true :=
    allDistinct_append_singleton hpath.distinct hy_not_path
  have hwalk_w : Walk liveEdges src w d := by
    have := hpath.valid.toWalk hpath.head_eq hpath.last_eq
    rw [hpath.len_eq] at this
    simpa using this
  have hwalk_y : Walk liveEdges src y (d + 1) :=
    Walk.trans hwalk_w (Walk.cons hne hedge (Walk.nil y))
  refine ⟨fun x hx => List.Mem.tail _ hx, fun e he => List.Mem.tail _ he, List.Mem.head _, ?_,
    ⟨hvalid', hhead', hlast', hlen', hdist'⟩, ?_⟩
  · intro z hz
    cases hz with
    | head => exact Or.inr hwalk_y
    | tail _ hmem => exact Or.inl hmem
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | h2
    · exact List.Mem.tail _ (hpath_vis x h1)
    · subst h2; exact List.Mem.head _

private theorem bfsExpandVertex_spec {n : Nat} {liveEdges : List (Fin n × Fin n)}
    {src w : Fin n} {d : Nat} {path : List (Fin n)}
    (hpath : PathAtDepth liveEdges src w d path) :
    ∀ (edges : List (Fin n × Fin n))
      (_hedges_sub : ∀ e ∈ edges, e ∈ liveEdges)
      (visited : List (Fin n)) (acc : List (Fin n × List (Fin n))),
      (∀ x ∈ path, x ∈ visited) →
      (∀ e ∈ acc, PathAtDepth liveEdges src e.1 (d + 1) e.2 ∧
        (∀ x ∈ e.2, x ∈ visited) ∧ e.1 ∈ visited) →
      let res := bfsExpandVertex w path edges visited acc
      (∀ x ∈ visited, x ∈ res.1) ∧
      (∀ e ∈ acc, e ∈ res.2) ∧
      (∀ z ∈ res.1, z ∈ visited ∨ (∃ p, (z, p) ∈ res.2 ∧ Walk liveEdges src z (d + 1))) ∧
      (∀ e ∈ res.2, PathAtDepth liveEdges src e.1 (d + 1) e.2 ∧
        (∀ x ∈ e.2, x ∈ res.1) ∧ e.1 ∈ res.1) ∧
      (∀ y, w ≠ y → ((w, y) ∈ edges ∨ (y, w) ∈ edges) → y ∈ res.1) := by
  intro edges
  induction edges with
  | nil =>
    intro _ visited acc _ hacc
    refine ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, hacc, ?_⟩
    intro y _ hmem
    rcases hmem with h1 | h2
    · exact False.elim (List.not_mem_nil h1)
    · exact False.elim (List.not_mem_nil h2)
  | cons edge rest ih =>
    rcases edge with ⟨x, y⟩
    intro hedges_sub visited acc hpath_vis hacc
    have hxy_live : (x, y) ∈ liveEdges := hedges_sub (x, y) (List.Mem.head _)
    have hrest_sub : ∀ e ∈ rest, e ∈ liveEdges := fun e he => hedges_sub e (List.Mem.tail _ he)
    -- Step 1: check (x, y) with x == w
    let cond1 := (x == w && y != w && notIn y visited)
    let v1 := if cond1 then y :: visited else visited
    let a1 := if cond1 then (y, path ++ [y]) :: acc else acc
    have hstep1 :
        (∀ z ∈ visited, z ∈ v1) ∧
        (∀ e ∈ acc, e ∈ a1) ∧
        (∀ z ∈ v1, z ∈ visited ∨ (∃ p, (z, p) ∈ a1 ∧ Walk liveEdges src z (d + 1))) ∧
        (∀ e ∈ a1, PathAtDepth liveEdges src e.1 (d + 1) e.2 ∧
          (∀ u ∈ e.2, u ∈ v1) ∧ e.1 ∈ v1) ∧
        (w ≠ y → x = w → y ∈ v1) := by
      by_cases hc1 : cond1 = true
      · simp only [v1, a1, hc1, ite_true]
        have hc1' : (x = w ∧ y ≠ w) ∧ notIn y visited = true := by
          simpa [cond1, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using hc1
        rcases hc1' with ⟨⟨rfl, hyne⟩, hynot⟩
        have hedge : isLiveEdge liveEdges x y = true := isLiveEdge_of_mem hxy_live
        rcases step_preserve hpath hpath_vis (Ne.symm hyne) hedge hynot with
          ⟨hsubV, hsubA, hyin, hnew, hpd, hpv⟩
        refine ⟨hsubV, hsubA, ?_, ?_, fun _ _ => hyin⟩
        · intro z hz
          cases hz with
          | head =>
            rcases hnew y (List.Mem.head _) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨path ++ [y], List.Mem.head _, h2⟩
          | tail _ hm => exact Or.inl hm
        · intro e he
          cases he with
          | head => exact ⟨hpd, hpv, hyin⟩
          | tail _ hm =>
            rcases hacc e hm with ⟨h1, h2, h3⟩
            exact ⟨h1, fun u hu => hsubV u (h2 u hu), hsubV _ h3⟩
      · have hcf : cond1 = false := Bool.eq_false_iff.mpr hc1
        simp only [v1, a1, hcf, Bool.false_eq_true, ite_false]
        refine ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, hacc, ?_⟩
        intro hwy hxw
        subst hxw
        have hyn : notIn y visited = false := by
          cases hn : notIn y visited
          · rfl
          · exfalso; apply hc1
            simp [cond1, Ne.symm hwy, hn]
        exact (notIn_false_iff_mem y visited).mp hyn
    -- Step 2: check (y, x) with y == w
    let cond2 := (y == w && x != w && notIn x v1)
    let v2 := if cond2 then x :: v1 else v1
    let a2 := if cond2 then (x, path ++ [x]) :: a1 else a1
    have hpath_v1 : ∀ u ∈ path, u ∈ v1 := fun u hu => hstep1.1 u (hpath_vis u hu)
    have hstep2 :
        (∀ z ∈ v1, z ∈ v2) ∧
        (∀ e ∈ a1, e ∈ a2) ∧
        (∀ z ∈ v2, z ∈ v1 ∨ (∃ p, (z, p) ∈ a2 ∧ Walk liveEdges src z (d + 1))) ∧
        (∀ e ∈ a2, PathAtDepth liveEdges src e.1 (d + 1) e.2 ∧
          (∀ u ∈ e.2, u ∈ v2) ∧ e.1 ∈ v2) ∧
        (w ≠ x → y = w → x ∈ v2) := by
      by_cases hc2 : cond2 = true
      · simp only [v2, a2, hc2, ite_true]
        have hc2' : (y = w ∧ x ≠ w) ∧ notIn x v1 = true := by
          simpa [cond2, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using hc2
        rcases hc2' with ⟨⟨rfl, hxne⟩, hxnot⟩
        have hedge : isLiveEdge liveEdges y x = true := isLiveEdge_of_mem_rev hxy_live
        rcases step_preserve hpath hpath_v1 (Ne.symm hxne) hedge hxnot with
          ⟨hsubV, hsubA, hxin, hnew, hpd, hpv⟩
        refine ⟨hsubV, hsubA, ?_, ?_, fun _ _ => hxin⟩
        · intro z hz
          cases hz with
          | head =>
            rcases hnew x (List.Mem.head _) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨path ++ [x], List.Mem.head _, h2⟩
          | tail _ hm => exact Or.inl hm
        · intro e he
          cases he with
          | head => exact ⟨hpd, hpv, hxin⟩
          | tail _ hm =>
            rcases hstep1.2.2.2.1 e hm with ⟨h1, h2, h3⟩
            exact ⟨h1, fun u hu => hsubV u (h2 u hu), hsubV _ h3⟩
      · have hcf : cond2 = false := Bool.eq_false_iff.mpr hc2
        simp only [v2, a2, hcf, Bool.false_eq_true, ite_false]
        refine ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, hstep1.2.2.2.1, ?_⟩
        intro hwx hyw
        subst hyw
        have hxn : notIn x v1 = false := by
          cases hn : notIn x v1
          · rfl
          · exfalso; apply hc2
            simp [cond2, Ne.symm hwx, hn]
        exact (notIn_false_iff_mem x v1).mp hxn
    -- Step 3: recursive call on rest
    have hpath_v2 : ∀ u ∈ path, u ∈ v2 := fun u hu => hstep2.1 u (hpath_v1 u hu)
    have hrec := ih hrest_sub v2 a2 hpath_v2 hstep2.2.2.2.1
    have heq_res : bfsExpandVertex w path ((x, y) :: rest) visited acc =
        bfsExpandVertex w path rest v2 a2 := by
      simp only [bfsExpandVertex]
      cases h1 : (x == w && y != w && notIn y visited)
      · have hv1 : v1 = visited := by simp [v1, cond1, h1]
        have ha1 : a1 = acc := by simp [a1, cond1, h1]
        cases h2 : (y == w && x != w && notIn x visited)
        · have hv2 : v2 = visited := by simp [v2, cond2, hv1, h2]
          have ha2 : a2 = acc := by simp [a2, cond2, hv1, ha1, h2]
          simp [h2, hv2, ha2]
        · have hv2 : v2 = x :: visited := by simp [v2, cond2, hv1, h2]
          have ha2 : a2 = (x, path ++ [x]) :: acc := by simp [a2, cond2, hv1, ha1, h2]
          simp [h2, hv2, ha2]
      · have hv1 : v1 = y :: visited := by simp [v1, cond1, h1]
        have ha1 : a1 = (y, path ++ [y]) :: acc := by simp [a1, cond1, h1]
        cases h2 : (y == w && x != w && notIn x (y :: visited))
        · have hv2 : v2 = y :: visited := by simp [v2, cond2, hv1, h2]
          have ha2 : a2 = (y, path ++ [y]) :: acc := by simp [a2, cond2, hv1, ha1, h2]
          simp [h2, hv2, ha2]
        · have hv2 : v2 = x :: y :: visited := by simp [v2, cond2, hv1, h2]
          have ha2 : a2 = (x, path ++ [x]) :: (y, path ++ [y]) :: acc := by
            simp [a2, cond2, hv1, ha1, h2]
          simp [h2, hv2, ha2]
    rw [heq_res]
    refine ⟨fun z hz => hrec.1 z (hstep2.1 z (hstep1.1 z hz)),
            fun e he => hrec.2.1 e (hstep2.2.1 e (hstep1.2.1 e he)),
            ?_, hrec.2.2.2.1, ?_⟩
    · intro z hz
      rcases hrec.2.2.1 z hz with hz2 | ⟨p, hp, hw⟩
      · rcases hstep2.2.2.1 z hz2 with hz1 | ⟨p, hp, hw⟩
        · rcases hstep1.2.2.1 z hz1 with hz0 | ⟨p, hp, hw⟩
          · exact Or.inl hz0
          · exact Or.inr ⟨p, hrec.2.1 _ (hstep2.2.1 _ hp), hw⟩
        · exact Or.inr ⟨p, hrec.2.1 _ hp, hw⟩
      · exact Or.inr ⟨p, hp, hw⟩
    · intro z hwz hmem
      rcases hmem with h1 | h2
      · cases h1 with
        | head => exact hrec.1 y (hstep2.1 y (hstep1.2.2.2.2 hwz rfl))
        | tail _ hr => exact hrec.2.2.2.2 z hwz (Or.inl hr)
      · cases h2 with
        | head => exact hrec.1 x (hstep2.2.2.2.2 hwz rfl)
        | tail _ hr => exact hrec.2.2.2.2 z hwz (Or.inr hr)

private theorem bfsExpandFrontier_spec {n : Nat} (liveEdges : List (Fin n × Fin n))
    (src : Fin n) (d : Nat) :
    ∀ (frontier : List (Fin n × List (Fin n)))
      (visited : List (Fin n)) (acc : List (Fin n × List (Fin n))),
      (∀ e ∈ frontier, PathAtDepth liveEdges src e.1 d e.2 ∧ ∀ x ∈ e.2, x ∈ visited) →
      (∀ e ∈ acc, PathAtDepth liveEdges src e.1 (d + 1) e.2 ∧
        (∀ x ∈ e.2, x ∈ visited) ∧ e.1 ∈ visited) →
      let res := bfsExpandFrontier liveEdges frontier visited acc
      (∀ x ∈ visited, x ∈ res.1) ∧
      (∀ e ∈ acc, e ∈ res.2) ∧
      (∀ z ∈ res.1, z ∈ visited ∨ (∃ p, (z, p) ∈ res.2 ∧ Walk liveEdges src z (d + 1))) ∧
      (∀ e ∈ res.2, PathAtDepth liveEdges src e.1 (d + 1) e.2 ∧
        (∀ x ∈ e.2, x ∈ res.1) ∧ e.1 ∈ res.1) ∧
      (∀ w p y, (w, p) ∈ frontier → w ≠ y → isLiveEdge liveEdges w y = true → y ∈ res.1) := by
  intro frontier
  induction frontier with
  | nil =>
    intro visited acc _ hacc
    refine ⟨fun _ h => h, fun _ h => h, fun _ h => Or.inl h, hacc, ?_⟩
    intro _ _ _ hm; cases hm
  | cons entry rest ih =>
    rcases entry with ⟨w, path⟩
    intro visited acc hfr hacc
    have hw_spec := hfr (w, path) (List.Mem.head _)
    have hv := bfsExpandVertex_spec hw_spec.1 liveEdges (fun _ h => h) visited acc hw_spec.2 hacc
    let v1 := (bfsExpandVertex w path liveEdges visited acc).1
    let a1 := (bfsExpandVertex w path liveEdges visited acc).2
    have hrest_fr : ∀ e ∈ rest, PathAtDepth liveEdges src e.1 d e.2 ∧ ∀ x ∈ e.2, x ∈ v1 := by
      intro e he
      have h := hfr e (List.Mem.tail _ he)
      exact ⟨h.1, fun x hx => hv.1 x (h.2 x hx)⟩
    have hrec := ih v1 a1 hrest_fr hv.2.2.2.1
    change (∀ x ∈ visited, x ∈ (bfsExpandFrontier liveEdges rest v1 a1).1) ∧
           (∀ e ∈ acc, e ∈ (bfsExpandFrontier liveEdges rest v1 a1).2) ∧
           (∀ z ∈ (bfsExpandFrontier liveEdges rest v1 a1).1,
              z ∈ visited ∨ (∃ p, (z, p) ∈ (bfsExpandFrontier liveEdges rest v1 a1).2 ∧
                Walk liveEdges src z (d + 1))) ∧
           (∀ e ∈ (bfsExpandFrontier liveEdges rest v1 a1).2,
              PathAtDepth liveEdges src e.1 (d + 1) e.2 ∧
              (∀ x ∈ e.2, x ∈ (bfsExpandFrontier liveEdges rest v1 a1).1) ∧
              e.1 ∈ (bfsExpandFrontier liveEdges rest v1 a1).1) ∧
           (∀ u p y, (u, p) ∈ (w, path) :: rest → u ≠ y → isLiveEdge liveEdges u y = true →
              y ∈ (bfsExpandFrontier liveEdges rest v1 a1).1)
    refine ⟨fun x hx => hrec.1 x (hv.1 x hx),
            fun e he => hrec.2.1 e (hv.2.1 e he),
            ?_, hrec.2.2.2.1, ?_⟩
    · intro z hz
      rcases hrec.2.2.1 z hz with hz1 | ⟨p, hp, hw⟩
      · rcases hv.2.2.1 z hz1 with hz0 | ⟨p, hp, hw⟩
        · exact Or.inl hz0
        · exact Or.inr ⟨p, hrec.2.1 _ hp, hw⟩
      · exact Or.inr ⟨p, hp, hw⟩
    · intro u p y hmem huy hedge
      cases hmem with
      | head =>
        exact hrec.1 y (hv.2.2.2.2 y huy (exists_mem_of_isLiveEdge hedge))
      | tail _ hrest =>
        exact hrec.2.2.2.2 u p y hrest huy hedge

/-- Main invariant proof for `bfsLoop`. -/
private theorem bfsLoop_invariant {n : Nat} (liveEdges : List (Fin n × Fin n))
    (src target : Fin n) :
    ∀ (fuel d : Nat) (visited : List (Fin n)) (frontier : List (Fin n × List (Fin n))),
      (∀ z ∈ visited, ∃ k, k ≤ d ∧ Walk liveEdges src z k) →
      (∀ z k, k ≤ d → Walk liveEdges src z k → z ∈ visited) →
      (∀ e ∈ frontier, PathAtDepth liveEdges src e.1 d e.2 ∧ ∀ x ∈ e.2, x ∈ visited) →
      (∀ z, IsGraphDist liveEdges src z d → ∃ p, (z, p) ∈ frontier) →
      (∀ k, k < d → ¬ Walk liveEdges src target k) →
      (∀ p, bfsLoop liveEdges target fuel visited frontier = some p →
        ∃ d', PathAtDepth liveEdges src target d' p ∧ IsGraphDist liveEdges src target d') ∧
      (∀ dt, IsGraphDist liveEdges src target dt → dt ≤ d + fuel →
        (bfsLoop liveEdges target fuel visited frontier).isSome = true)
  | 0, d, visited, frontier, _, _, hfr_spec, hfr_comp, hno_lt => by
    simp only [bfsLoop]
    constructor
    · intro p hp
      have hmem := bfsFindTarget_some hp
      have hpd := (hfr_spec (target, p) hmem).1
      have hw : Walk liveEdges src target d := by
        have := hpd.valid.toWalk hpd.head_eq hpd.last_eq
        rw [hpd.len_eq] at this; simpa using this
      refine ⟨d, hpd, hw, ?_⟩
      intro k hwk
      by_cases hlt : k < d
      · exact False.elim (hno_lt k hlt hwk)
      · exact Nat.le_of_not_lt hlt
    · intro dt hdt hle
      have heq : dt = d := by
        have h1 : d ≤ dt := by
          by_cases hlt : dt < d
          · exact False.elim (hno_lt dt hlt hdt.1)
          · exact Nat.le_of_not_lt hlt
        omega
      subst heq
      rcases hfr_comp target hdt with ⟨p, hmem⟩
      cases hf : bfsFindTarget target frontier with
      | none => exact False.elim (bfsFindTarget_none hf p hmem)
      | some _ => rfl
  | fuel + 1, d, visited, frontier, hvis_reach, hvis_comp, hfr_spec, hfr_comp, hno_lt => by
    simp only [bfsLoop]
    cases hf : bfsFindTarget target frontier with
    | some p =>
      constructor
      · intro p' hp'
        simp only [Option.some.injEq] at hp'; subst hp'
        have hmem := bfsFindTarget_some hf
        have hpd := (hfr_spec (target, p) hmem).1
        have hw : Walk liveEdges src target d := by
          have := hpd.valid.toWalk hpd.head_eq hpd.last_eq
          rw [hpd.len_eq] at this; simpa using this
        refine ⟨d, hpd, hw, ?_⟩
        intro k hwk
        by_cases hlt : k < d
        · exact False.elim (hno_lt k hlt hwk)
        · exact Nat.le_of_not_lt hlt
      · intro _ _ _; rfl
    | none =>
      have hnot_d : ¬ Walk liveEdges src target d := by
        intro hwd
        have hdist : IsGraphDist liveEdges src target d := by
          refine ⟨hwd, fun k hwk => ?_⟩
          by_cases hlt : k < d
          · exact False.elim (hno_lt k hlt hwk)
          · exact Nat.le_of_not_lt hlt
        rcases hfr_comp target hdist with ⟨p, hmem⟩
        exact bfsFindTarget_none hf p hmem
      have hno_lt' : ∀ k, k < d + 1 → ¬ Walk liveEdges src target k := by
        intro k hk
        by_cases hlt : k < d
        · exact hno_lt k hlt
        · have : k = d := by omega
          subst this; exact hnot_d
      have hexp := bfsExpandFrontier_spec liveEdges src d frontier visited [] hfr_spec
        (fun _ hm => False.elim (List.not_mem_nil hm))
      let res := bfsExpandFrontier liveEdges frontier visited []
      have hvis_reach' : ∀ z ∈ res.1, ∃ k, k ≤ d + 1 ∧ Walk liveEdges src z k := by
        intro z hz
        rcases hexp.2.2.1 z hz with hz0 | ⟨_, _, hw⟩
        · rcases hvis_reach z hz0 with ⟨k, hk, hw⟩
          exact ⟨k, Nat.le_succ_of_le hk, hw⟩
        · exact ⟨d + 1, Nat.le_refl _, hw⟩
      -- Every vertex at exact distance d + 1 is in res.1 and res.2
      have hdist_in_next : ∀ z, IsGraphDist liveEdges src z (d + 1) →
          z ∈ res.1 ∧ ∃ p, (z, p) ∈ res.2 := by
        intro z hdz
        -- Decompose walk of length d + 1 from its end via symmetry
        have hwsym := hdz.1.symm
        cases hwsym with
        | @cons _ w _ _ hzw hedge hrest =>
          have hsrc_w : Walk liveEdges src w d := hrest.symm
          have hdw : IsGraphDist liveEdges src w d := by
            refine ⟨hsrc_w, fun k hwk => ?_⟩
            by_cases hlt : k < d
            · have hshort : Walk liveEdges src z (k + 1) :=
                Walk.trans hwk (Walk.cons (Ne.symm hzw) (by rw [isLiveEdge_symm]; exact hedge) (Walk.nil z))
              have hle := hdz.2 (k + 1) hshort
              omega
            · exact Nat.le_of_not_lt hlt
          rcases hfr_comp w hdw with ⟨pw, hmem_w⟩
          have hz_in_res1 : z ∈ res.1 :=
            hexp.2.2.2.2 w pw z hmem_w (Ne.symm hzw) (by rw [isLiveEdge_symm]; exact hedge)
          have hz_not_vis : z ∉ visited := by
            intro hzv
            rcases hvis_reach z hzv with ⟨k, hk, hwk⟩
            have hle := hdz.2 k hwk
            omega
          rcases hexp.2.2.1 z hz_in_res1 with hzv | ⟨pz, hpz, _⟩
          · exact False.elim (hz_not_vis hzv)
          · exact ⟨hz_in_res1, pz, hpz⟩
      have hvis_comp' : ∀ z k, k ≤ d + 1 → Walk liveEdges src z k → z ∈ res.1 := by
        intro z k hk hwk
        by_cases hle : k ≤ d
        · exact hexp.1 z (hvis_comp z k hle hwk)
        · rcases IsGraphDist.exists_of_walk hwk with ⟨dz, hdz_le, hdz⟩
          by_cases hdz_d : dz ≤ d
          · exact hexp.1 z (hvis_comp z dz hdz_d hdz.1)
          · have : dz = d + 1 := by omega
            subst this
            exact (hdist_in_next z hdz).1
      have hfr_spec' : ∀ e ∈ res.2, PathAtDepth liveEdges src e.1 (d + 1) e.2 ∧
          ∀ x ∈ e.2, x ∈ res.1 :=
        fun e he => ⟨(hexp.2.2.2.1 e he).1, (hexp.2.2.2.1 e he).2.1⟩
      have hfr_comp' : ∀ z, IsGraphDist liveEdges src z (d + 1) → ∃ p, (z, p) ∈ res.2 :=
        fun z hdz => (hdist_in_next z hdz).2
      have hih := bfsLoop_invariant liveEdges src target fuel (d + 1) res.1 res.2
        hvis_reach' hvis_comp' hfr_spec' hfr_comp' hno_lt'
      refine ⟨hih.1, fun dt hdt hle => hih.2 dt hdt (by omega)⟩

/-- Soundness and exact shortest-path optimality of `bfsPath`:
    any returned path `p` is a valid simple walk from `src` to `dst` whose edge count
    `p.length - 1` equals the exact shortest-path distance in `liveEdges`. -/
theorem bfsPath_sound_and_shortest {n : Nat} (liveEdges : List (Fin n × Fin n))
    (src dst : Fin n) (p : List (Fin n))
    (h : bfsPath liveEdges src dst = some p) :
    ValidPath liveEdges p ∧
    p.head? = some src ∧
    p.getLast? = some dst ∧
    allDistinct p = true ∧
    IsGraphDist liveEdges src dst (p.length - 1) := by
  have hinv := bfsLoop_invariant liveEdges src dst n 0 [src] [(src, [src])]
    (fun z hz => by rw [List.mem_singleton] at hz; subst hz; exact ⟨0, Nat.le_refl 0, Walk.nil z⟩)
    (fun z k hk hw => by
      have : k = 0 := Nat.eq_zero_of_le_zero hk
      subst this; rw [hw.eq_of_zero]; exact List.Mem.head _)
    (fun e he => by
      rw [List.mem_singleton] at he; subst he
      exact ⟨⟨ValidPath.single src, rfl, rfl, rfl, rfl⟩, fun x hx => hx⟩)
    (fun z hz => by
      have := hz.1.eq_of_zero; subst this
      exact ⟨[src], List.Mem.head _⟩)
    (fun k hk => False.elim (Nat.not_lt_zero k hk))
  rcases hinv.1 p h with ⟨d', hpd, hdist⟩
  rw [hpd.len_eq]
  simpa using And.intro hpd.valid (And.intro hpd.head_eq (And.intro hpd.last_eq
    (And.intro hpd.distinct hdist)))

/-- Completeness of `bfsPath`: if any walk joins `src` and `dst`, `bfsPath` succeeds. -/
theorem bfsPath_complete {n : Nat} (liveEdges : List (Fin n × Fin n))
    (src dst : Fin n) (hconn : ∃ k, Walk liveEdges src dst k) :
    (bfsPath liveEdges src dst).isSome = true := by
  rcases hconn with ⟨k, hw⟩
  rcases IsGraphDist.exists_of_walk hw with ⟨dt, _, hdt⟩
  have hlt : dt < n := hdt.lt_n
  have hinv := bfsLoop_invariant liveEdges src dst n 0 [src] [(src, [src])]
    (fun z hz => by rw [List.mem_singleton] at hz; subst hz; exact ⟨0, Nat.le_refl 0, Walk.nil z⟩)
    (fun z k hk hw => by
      have : k = 0 := Nat.eq_zero_of_le_zero hk
      subst this; rw [hw.eq_of_zero]; exact List.Mem.head _)
    (fun e he => by
      rw [List.mem_singleton] at he; subst he
      exact ⟨⟨ValidPath.single src, rfl, rfl, rfl, rfl⟩, fun x hx => hx⟩)
    (fun z hz => by
      have := hz.1.eq_of_zero; subst this
      exact ⟨[src], List.Mem.head _⟩)
    (fun k hk => False.elim (Nat.not_lt_zero k hk))
  exact hinv.2 dt hdt (by omega)

/-! ## 4. Verified Whole-Circuit Permutation-Tracking Router (`routeCircuit`) -/

/-- Drop the last element of a list (`[p₀, ..., p_{k-1}, p_k]` ↦ `[p₀, ..., p_{k-1}]`). -/
def dropLast {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: xs => x :: dropLast xs

private theorem dropLast_append_singleton {α : Type} (xs : List α) (y : α) :
    dropLast (xs ++ [y]) = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [List.cons_append, dropLast]
      exact congrArg (a :: ·) ih

private theorem eq_dropLast_append_last {α : Type} :
    ∀ {xs : List α} {y : α}, xs.getLast? = some y → xs = dropLast xs ++ [y]
  | [], _, h => by simp at h
  | [a], y, h => by simp at h; subst h; rfl
  | a :: b :: rest, y, h => by
    have h' : (b :: rest).getLast? = some y := by simpa [List.getLast?_cons_cons] using h
    have ih := eq_dropLast_append_last h'
    simp only [dropLast, List.cons_append]
    exact congrArg (a :: ·) ih

/-- Route a single parametric gate `g` under current layout `σ`, returning the
    hardware-valid physical gates and updated layout `σ'`. -/
def routeGate {Angle : Type} {n : Nat} (liveEdges : List (Fin n × Fin n))
    (σ : QPerm n) (g : PGate Angle n) : Option (PCircuit Angle n × QPerm n) :=
  PGate.casesOn (motive := fun _ => Option (PCircuit Angle n × QPerm n)) g
    (fun q => some ([PGate.X (σ.fwd q)], σ))
    (fun q => some ([PGate.Z (σ.fwd q)], σ))
    (fun q => some ([PGate.S (σ.fwd q)], σ))
    (fun q => some ([PGate.T (σ.fwd q)], σ))
    (fun q => some ([PGate.H (σ.fwd q)], σ))
    (fun q θ => some ([PGate.RZ (σ.fwd q) θ], σ))
    (fun a b =>
      let pa := σ.fwd a
      let pb := σ.fwd b
      if pa == pb then some ([], σ)
      else Option.casesOn (motive := fun _ => Option (PCircuit Angle n × QPerm n))
        (bfsPath liveEdges pa pb) none (fun path =>
          let swapEdges := swapPathEdges (dropLast path)
          let σ' := QPerm.applySwaps σ swapEdges
          some (swapEdgesCX swapEdges ++ [PGate.CX (σ'.fwd a) (σ'.fwd b)], σ')))
    (fun a b =>
      let pa := σ.fwd a
      let pb := σ.fwd b
      if pa == pb then some ([], σ)
      else Option.casesOn (motive := fun _ => Option (PCircuit Angle n × QPerm n))
        (bfsPath liveEdges pa pb) none (fun path =>
          let swapEdges := swapPathEdges (dropLast path)
          let σ' := QPerm.applySwaps σ swapEdges
          some (swapEdgesCX swapEdges ++ [PGate.CZ (σ'.fwd a) (σ'.fwd b)], σ')))
    (fun a b =>
      let pa := σ.fwd a
      let pb := σ.fwd b
      if pa == pb then some ([], σ)
      else Option.casesOn (motive := fun _ => Option (PCircuit Angle n × QPerm n))
        (bfsPath liveEdges pa pb) none (fun path =>
          let swapEdges := swapPathEdges (dropLast path)
          let σ' := QPerm.applySwaps σ swapEdges
          some (swapEdgesCX swapEdges ++ [PGate.SWAP (σ'.fwd a) (σ'.fwd b)], σ')))

/-- Whole-circuit permutation-tracking BFS router from arbitrary initial layout `σ₀`. -/
def routeCircuit {Angle : Type} {n : Nat} (liveEdges : List (Fin n × Fin n))
    (σ₀ : QPerm n) : PCircuit Angle n → Option (PCircuit Angle n × QPerm n)
  | [] => some ([], σ₀)
  | g :: gs =>
    Option.casesOn (motive := fun _ => Option (PCircuit Angle n × QPerm n))
      (routeGate liveEdges σ₀ g) none (fun r1 =>
        Option.casesOn (motive := fun _ => Option (PCircuit Angle n × QPerm n))
          (routeCircuit liveEdges r1.2 gs) none (fun r2 =>
            some (r1.1 ++ r2.1, r2.2)))

/-- `1` for parametric two-qubit gates (`CX`, `CZ`, `SWAP`), `0` for single-qubit gates. -/
def isPTwoQubitGate {Angle : Type} {n : Nat} (g : PGate Angle n) : Nat :=
  PGate.casesOn (motive := fun _ => Nat) g
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)

/-- Count of two-qubit gates (`CX`, `CZ`, `SWAP`) in a parametric circuit. -/
def pTwoQubitCount {Angle : Type} {n : Nat} : PCircuit Angle n → Nat
  | [] => 0
  | g :: gs => isPTwoQubitGate g + pTwoQubitCount gs

private theorem pTwoQubitCount_append {Angle : Type} {n : Nat} (c1 c2 : PCircuit Angle n) :
    pTwoQubitCount (c1 ++ c2) = pTwoQubitCount c1 + pTwoQubitCount c2 := by
  induction c1 with
  | nil => simp [pTwoQubitCount]
  | cons g gs ih =>
    simp only [List.cons_append, pTwoQubitCount, ih]
    omega

private theorem pTwoQubitCount_swapEdgesCX {Angle : Type} {n : Nat}
    (es : List (Fin n × Fin n)) :
    pTwoQubitCount (swapEdgesCX (Angle := Angle) es) = 3 * es.length := by
  induction es with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [swapEdgesCX, swapCX, pTwoQubitCount_append, pTwoQubitCount, isPTwoQubitGate, List.length_cons, ih]
    omega

private theorem pHardwareValid_append {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (c1 c2 : PCircuit Angle n) :
    pHardwareValid liveEdges (c1 ++ c2) =
      (pHardwareValid liveEdges c1 && pHardwareValid liveEdges c2) := by
  simp [pHardwareValid, List.all_append]

private theorem swapPathEdges_length_eq {n : Nat} (a : Fin n) (mids : List (Fin n)) :
    (swapPathEdges (a :: mids)).length = mids.length := by
  induction mids generalizing a with
  | nil => rfl
  | cons b rest ih => simp [swapPathEdges, ih]

private theorem validPath_swap_props {n : Nat} {liveEdges : List (Fin n × Fin n)} :
    ∀ {a : Fin n} {mids : List (Fin n)} {pb : Fin n},
      ValidPath liveEdges ((a :: mids) ++ [pb]) →
      edgesDistinct (swapPathEdges (a :: mids)) = true ∧
      (∀ e ∈ swapPathEdges (a :: mids), isLiveEdge liveEdges e.1 e.2 = true) ∧
      isLiveEdge liveEdges (pathLast a mids) pb = true
  | a, [], pb, hp => by
    cases hp with
    | cons _ hedge _ => exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm), hedge⟩
  | a, b :: rest, pb, hp => by
    simp only [List.cons_append] at hp
    cases hp with
    | cons hab hedge hrest =>
      rcases validPath_swap_props hrest with ⟨hd, hall, hlast⟩
      refine ⟨?_, ?_, hlast⟩
      · simp only [swapPathEdges, edgesDistinct, Bool.and_eq_true, bne_iff_ne]
        exact ⟨hab, hd⟩
      · intro e hm
        simp only [swapPathEdges, List.mem_cons] at hm
        rcases hm with rfl | htail
        · exact hedge
        · exact hall e htail

private theorem pHardwareValid_swapEdgesCX {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (es : List (Fin n × Fin n))
    (h : ∀ e ∈ es, isLiveEdge liveEdges e.1 e.2 = true) :
    pHardwareValid liveEdges (swapEdgesCX (Angle := Angle) es) = true := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have huv : isLiveEdge liveEdges u v = true := h (u, v) (List.Mem.head _)
    have hvu : isLiveEdge liveEdges v u = true := by rw [isLiveEdge_symm]; exact huv
    have hrest := ih (fun e' hm => h e' (List.Mem.tail _ hm))
    simp only [swapEdgesCX, swapCX, pHardwareValid_append]
    have hsw : pHardwareValid liveEdges [PGate.CX (Angle := Angle) u v, PGate.CX v u, PGate.CX u v] = true := by
      simp only [pHardwareValid, List.all_cons, List.all_nil, pGateHardwareValid, Bool.and_true]
      change (isLiveEdge liveEdges u v && (isLiveEdge liveEdges v u && isLiveEdge liveEdges u v)) = true
      simp [huv, hvu]
    simp [hsw, hrest]

private theorem allDistinct_split_last {n : Nat} {xs : List (Fin n)} {y : Fin n}
    (h : allDistinct (xs ++ [y]) = true) :
    allDistinct xs = true ∧ notIn y xs = true := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    simp only [List.cons_append, allDistinct, Bool.and_eq_true] at h
    rcases ih h.2 with ⟨hd, hny⟩
    have ha_not_in : a ∉ rest ++ [y] := (notIn_true_iff_not_mem a (rest ++ [y])).mp h.1
    have ha_rest : notIn a rest = true :=
      (notIn_true_iff_not_mem a rest).mpr (fun hm => ha_not_in (List.mem_append_left [y] hm))
    have hya : y ≠ a := fun heq => ha_not_in (by subst heq; exact List.mem_append_right rest (List.Mem.head _))
    refine ⟨?_, ?_⟩
    · simp [allDistinct, ha_rest, hd]
    · simp [notIn, hya, hny]

private theorem evalPGate_self_2q {M : PhaseModel} {n : Nat} (g : PGate M.Angle n) (ψ : PState M n)
    (hself : match g with | .CX a b | .CZ a b | .SWAP a b => a = b | _ => False) :
    evalPGate M g ψ ≈ₚ ψ := by
  cases g with
  | CX a b =>
    simp only at hself; subst hself
    intro st; simp [evalPGate]
  | CZ a b =>
    simp only at hself; subst hself
    intro st; simp [evalPGate]
  | SWAP a b =>
    simp only at hself; subst hself
    intro st
    simp only [evalPGate]
    have hs : swapBits st a a = st := by
      funext i; unfold swapBits; by_cases h : i = a <;> simp [h]
    rw [hs]
  | _ => cases hself

private theorem mapPCircuit_ext {Angle : Type} {n : Nat} {σ τ : QPerm n}
    (h : ∀ i, σ.fwd i = τ.fwd i) (c : PCircuit Angle n) :
    mapPCircuit σ c = mapPCircuit τ c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    have hg : mapPGate σ g = mapPGate τ g := by cases g <;> simp [mapPGate, h]
    simp [mapPCircuit, hg, ih]

/-- Helper proving all properties of one `routeGate` call for a 2-qubit gate `g` on `(a, b)`. -/
private theorem routeGate_2q_spec (M : PhaseModel) {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ : QPerm n) (g : PGate M.Angle n) (a b : Fin n)
    (hg : g = PGate.CX a b ∨ g = PGate.CZ a b ∨ g = PGate.SWAP a b)
    {c1 : PCircuit M.Angle n} {σ' : QPerm n}
    (h : routeGate liveEdges σ g = some (c1, σ')) :
    PCircuitEquivPerm M [mapPGate σ g] c1 (QPerm.comp σ' σ.symm) ∧
    pHardwareValid liveEdges c1 = true ∧
    (∀ D, 1 ≤ D → DiameterAtMost liveEdges D →
      pTwoQubitCount c1 ≤ (3 * D - 2) * pTwoQubitCount [g]) := by
  have hrg_eq : routeGate liveEdges σ g =
      (if σ.fwd a == σ.fwd b then some ([], σ)
       else match bfsPath liveEdges (σ.fwd a) (σ.fwd b) with
            | none => none
            | some path =>
              let sw := swapPathEdges (dropLast path)
              let σ1 := QPerm.applySwaps σ sw
              some (swapEdgesCX sw ++ [mapPGate σ1 g], σ1)) := by
    rcases hg with rfl | rfl | rfl <;> (
      unfold routeGate
      dsimp only
      by_cases h0 : (σ.fwd a == σ.fwd b) = true
      · simp [h0]
      · simp only [h0]
        cases bfsPath liveEdges (σ.fwd a) (σ.fwd b) <;> rfl)
  rw [hrg_eq] at h
  by_cases hab : σ.fwd a = σ.fwd b
  · have hbeq : (σ.fwd a == σ.fwd b) = true := beq_iff_eq.mpr hab
    simp only [hbeq, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨?_, rfl, ?_⟩
    · intro ψ st
      have hself_cond : match mapPGate σ g with | .CX x y | .CZ x y | .SWAP x y => x = y | _ => False := by
        rcases hg with rfl | rfl | rfl <;> simpa [mapPGate] using hab
      have hself : evalPGate M (mapPGate σ g) ψ st = ψ st :=
        evalPGate_self_2q (mapPGate σ g) ψ hself_cond st
      have hcomp : permuteState (QPerm.comp σ σ.symm) (evalPGate M (mapPGate σ g) ψ) st =
          evalPGate M (mapPGate σ g) ψ st :=
        permuteState_ext (M := M) (σ := QPerm.comp σ σ.symm) (τ := QPerm.id n)
          (fun i => by simp [QPerm.comp, QPerm.symm, QPerm.id, σ.fwd_inv]) _ st
      simp only [evalPCircuit]
      exact hself.symm.trans hcomp.symm
    · intro D _ _; simp [pTwoQubitCount]
  · have hbeq : (σ.fwd a == σ.fwd b) = false := beq_false_of_ne hab
    simp only [hbeq, Bool.false_eq_true, ite_false] at h
    cases hbfs : bfsPath liveEdges (σ.fwd a) (σ.fwd b) with
    | none => rw [hbfs] at h; cases h
    | some path =>
      rw [hbfs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases bfsPath_sound_and_shortest liveEdges (σ.fwd a) (σ.fwd b) path hbfs with
        ⟨hvalid, hhead, hlast, hdist, hgraphdist⟩
      have hsplit := eq_dropLast_append_last hlast
      cases hdl : dropLast path with
      | nil =>
        rw [hdl] at hsplit; simp only [List.nil_append] at hsplit
        rw [hsplit] at hhead; simp at hhead
        exact False.elim (hab hhead.symm)
      | cons p0 mids =>
        have hp0 : p0 = σ.fwd a := by
          rw [hdl] at hsplit; rw [hsplit] at hhead; simp at hhead; exact hhead
        subst hp0
        rw [hdl] at hsplit
        have hvalid' : ValidPath liveEdges ((σ.fwd a :: mids) ++ [σ.fwd b]) := hsplit ▸ hvalid
        have hdist' : allDistinct ((σ.fwd a :: mids) ++ [σ.fwd b]) = true := hsplit ▸ hdist
        rcases allDistinct_split_last hdist' with ⟨hd_sw, hnb⟩
        rcases validPath_swap_props hvalid' with ⟨hed_dist, hed_live, hlast_edge⟩
        have hsw_len : (swapPathEdges (σ.fwd a :: mids)).length = mids.length :=
          swapPathEdges_length_eq (σ.fwd a) mids
        have hpath_len : path.length = mids.length + 2 := by
          rw [hsplit]; simp [List.length_append, List.length_cons]
        let sw := swapPathEdges (σ.fwd a :: mids)
        have hact_a : (QPerm.ofSwaps sw).fwd (σ.fwd a) = pathLast (σ.fwd a) mids :=
          ofSwaps_swapPathEdges_start (σ.fwd a) mids hd_sw
        have hact_b : (QPerm.ofSwaps sw).fwd (σ.fwd b) = σ.fwd b :=
          ofSwaps_swapPathEdges_other (σ.fwd a) mids (σ.fwd b) hnb
        have htau_eq : ∀ i, (QPerm.comp (QPerm.applySwaps σ sw) σ.symm).fwd i =
            (QPerm.ofSwaps sw).fwd i := fun i => by
          simp [QPerm.comp, QPerm.applySwaps, QPerm.symm, σ.fwd_inv]
        refine ⟨?_, ?_, ?_⟩
        · have h0 : PCircuitEquivPerm M [] (swapEdgesCX sw) (QPerm.ofSwaps sw) := by
            have he := perm_emit_swap_edges (M := M) (perm_refl M []) sw hed_dist
            have he' : PCircuitEquivPerm M [] ([] ++ swapEdgesCX sw) (QPerm.ofSwaps sw) :=
              perm_ext he (fun _ => rfl)
            simpa only [List.nil_append] using he'
          have h1 := perm_append_gate h0 (mapPGate σ g)
          have hgate_eq : mapPGate (QPerm.ofSwaps sw) (mapPGate σ g) =
              mapPGate (QPerm.applySwaps σ sw) g := by
            rcases hg with rfl | rfl | rfl <;> simp [mapPGate, QPerm.applySwaps, QPerm.comp]
          rw [hgate_eq] at h1
          simpa only [List.nil_append] using perm_ext h1 (fun i => (htau_eq i).symm)
        · rw [pHardwareValid_append]
          have hsw_ok := pHardwareValid_swapEdgesCX (Angle := M.Angle) liveEdges sw hed_live
          have hlast_ok : pHardwareValid liveEdges [mapPGate (QPerm.applySwaps σ sw) g] = true := by
            rcases hg with rfl | rfl | rfl <;> (
              simp only [pHardwareValid, List.all_cons, List.all_nil, Bool.and_true,
                mapPGate, pGateHardwareValid, QPerm.applySwaps, QPerm.comp]
              change isLiveEdge liveEdges ((QPerm.ofSwaps sw).fwd (σ.fwd a))
                ((QPerm.ofSwaps sw).fwd (σ.fwd b)) = true
              rw [hact_a, hact_b]
              exact hlast_edge)
          exact (Bool.and_eq_true _ _).mpr ⟨hsw_ok, hlast_ok⟩
        · intro D hD hdiam
          rcases hdiam (σ.fwd a) (σ.fwd b) with ⟨k, hkD, hwk⟩
          have hle : path.length - 1 ≤ k := hgraphdist.2 k hwk
          rw [pTwoQubitCount_append, pTwoQubitCount_swapEdgesCX]
          have hcnt_g : pTwoQubitCount [g] = 1 := by
            rcases hg with rfl | rfl | rfl <;> rfl
          have hcnt_mg : pTwoQubitCount [mapPGate (QPerm.applySwaps σ sw) g] = 1 := by
            rcases hg with rfl | rfl | rfl <;> rfl
          rw [hcnt_g, hcnt_mg, Nat.mul_one]
          change 3 * (swapPathEdges (σ.fwd a :: mids)).length + 1 ≤ 3 * D - 2
          rw [hsw_len]
          omega

/-- Helper proving all properties of one `routeGate` call. -/
private theorem routeGate_spec (M : PhaseModel) {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ : QPerm n) (g : PGate M.Angle n)
    {c1 : PCircuit M.Angle n} {σ' : QPerm n}
    (h : routeGate liveEdges σ g = some (c1, σ')) :
    PCircuitEquivPerm M [mapPGate σ g] c1 (QPerm.comp σ' σ.symm) ∧
    pHardwareValid liveEdges c1 = true ∧
    (∀ D, 1 ≤ D → DiameterAtMost liveEdges D →
      pTwoQubitCount c1 ≤ (3 * D - 2) * pTwoQubitCount [g]) := by
  cases g with
  | X q | Z q | S q | T q | H q | RZ q θ =>
    all_goals
      simp only [routeGate, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · exact perm_ext (perm_refl M _) (fun i => by simp [QPerm.comp, QPerm.symm, QPerm.id, σ.fwd_inv])
      · simp [pHardwareValid, pGateHardwareValid]
      · intro D _ _; simp [pTwoQubitCount, isPTwoQubitGate]
  | CX a b => exact routeGate_2q_spec M liveEdges σ (PGate.CX a b) a b (Or.inl rfl) h
  | CZ a b => exact routeGate_2q_spec M liveEdges σ (PGate.CZ a b) a b (Or.inr (Or.inl rfl)) h
  | SWAP a b => exact routeGate_2q_spec M liveEdges σ (PGate.SWAP a b) a b (Or.inr (Or.inr rfl)) h

/-- Completeness of `routeGate` on connected graphs. -/
theorem routeGate_complete {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (hconn : Connected liveEdges)
    (σ : QPerm n) (g : PGate Angle n) :
    (routeGate liveEdges σ g).isSome = true := by
  cases g with
  | X _ | Z _ | S _ | T _ | H _ | RZ _ _ => rfl
  | CX a b | CZ a b | SWAP a b =>
    all_goals
      simp only [routeGate]
      by_cases hab : σ.fwd a = σ.fwd b
      · simp [hab]
      · have hbeq : (σ.fwd a == σ.fwd b) = false := beq_false_of_ne hab
        simp only [hbeq, Bool.false_eq_true, ite_false]
        have hsome := bfsPath_complete liveEdges (σ.fwd a) (σ.fwd b) (hconn (σ.fwd a) (σ.fwd b))
        cases hb : bfsPath liveEdges (σ.fwd a) (σ.fwd b) with
        | none => rw [hb] at hsome; cases hsome
        | some _ => rfl

/-- Completeness of the whole-circuit router on any connected coupling graph. -/
theorem routeCircuit_complete {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (hconn : Connected liveEdges)
    (σ₀ : QPerm n) (c : PCircuit Angle n) :
    (routeCircuit liveEdges σ₀ c).isSome = true := by
  induction c generalizing σ₀ with
  | nil => rfl
  | cons g gs ih =>
    simp only [routeCircuit]
    have hg := routeGate_complete liveEdges hconn σ₀ g
    cases h1 : routeGate liveEdges σ₀ g with
    | none => rw [h1] at hg; cases hg
    | some res1 =>
      rcases res1 with ⟨c1, σ1⟩
      dsimp only
      have h2 := ih σ1
      cases hr : routeCircuit liveEdges σ1 gs with
      | none => rw [hr] at h2; cases h2
      | some _ => rfl

/-- End-to-end semantic soundness of `routeCircuit` for arbitrary initial layout `σ₀`
    and arbitrary `PhaseModel M`: running the routed circuit on the `σ₀`-placed input state
    equals the logical circuit output placed at `σ'`. -/
theorem routeCircuit_sound (M : PhaseModel) {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ₀ : QPerm n) (c : PCircuit M.Angle n)
    {c' : PCircuit M.Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    PCircuitEquivPerm M (mapPCircuit σ₀ c) c' (QPerm.comp σ' σ₀.symm) := by
  induction c generalizing σ₀ c' σ' with
  | nil =>
    simp only [routeCircuit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact perm_ext (perm_refl M []) (fun i => by simp [QPerm.comp, QPerm.symm, QPerm.id, σ₀.fwd_inv])
  | cons g gs ih =>
    simp only [routeCircuit] at h
    cases h1 : routeGate liveEdges σ₀ g with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rcases r1 with ⟨c1, σ1⟩
      rw [h1] at h; dsimp only at h
      cases h2 : routeCircuit liveEdges σ1 gs with
      | none => rw [h2] at h; cases h
      | some r2 =>
        rcases r2 with ⟨c2, σ2⟩
        rw [h2] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hg := (routeGate_spec M liveEdges σ₀ g h1).1
        have hgs := ih σ1 h2
        have hmap_gs : mapPCircuit (QPerm.comp σ1 σ₀.symm) (mapPCircuit σ₀ gs) = mapPCircuit σ1 gs := by
          rw [← mapPCircuit_comp]
          exact mapPCircuit_ext (fun i => by simp [QPerm.comp, QPerm.symm, σ₀.inv_fwd]) gs
        have hcomp := perm_compose hg (hmap_gs.symm ▸ hgs)
        have hlist : mapPCircuit σ₀ (g :: gs) = [mapPGate σ₀ g] ++ mapPCircuit σ₀ gs := rfl
        rw [hlist]
        refine perm_ext hcomp (fun i => ?_)
        simp [QPerm.comp, QPerm.symm, σ1.inv_fwd]

/-- Equivalent state-level corollary: placing logical input `ψ` at `σ₀` and executing `c'`
    yields the exact output of `c` at placement `σ'`. -/
theorem routeCircuit_sound_placed (M : PhaseModel) {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ₀ : QPerm n) (c : PCircuit M.Angle n)
    {c' : PCircuit M.Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    ∀ ψ : PState M n, evalPCircuit M c' (permuteState σ₀ ψ) ≈ₚ permuteState σ' (evalPCircuit M c ψ) := by
  have hsound := routeCircuit_sound M liveEdges σ₀ c h
  intro ψ b
  have h1 := hsound (permuteState σ₀ ψ) b
  have h2 := permuteState_congr (QPerm.comp σ' σ₀.symm) (evalPCircuit_permute M σ₀ c ψ) b
  have h3 := permuteState_ext (M := M) (σ := QPerm.comp (QPerm.comp σ' σ₀.symm) σ₀) (τ := σ')
    (fun i => by simp [QPerm.comp, QPerm.symm, σ₀.inv_fwd]) (evalPCircuit M c ψ) b
  rw [← permuteState_comp] at h2
  exact (h1.trans h2).trans h3

/-- End-to-end hardware validity: every two-qubit gate emitted by `routeCircuit`
    lies on a live undirected coupler of `liveEdges`. -/
theorem routeCircuit_hardwareValid {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ₀ : QPerm n) (c : PCircuit Angle n)
    {c' : PCircuit Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    pHardwareValid liveEdges c' = true := by
  -- Induction on the circuit; the layout is generalized because each gate may change it.
  induction c generalizing σ₀ c' σ' with
  | nil =>
    simp only [routeCircuit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons g gs ih =>
    simp only [routeCircuit] at h
    cases h1 : routeGate liveEdges σ₀ g with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rcases r1 with ⟨c1, σ1⟩
      rw [h1] at h; dsimp only at h
      cases h2 : routeCircuit liveEdges σ1 gs with
      | none => rw [h2] at h; cases h
      | some r2 =>
        rcases r2 with ⟨c2, σ2⟩
        rw [h2] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [pHardwareValid_append]
        have hok2 := ih σ1 h2
        have hok1 : pHardwareValid liveEdges c1 = true := by
          cases g with
          | X _ | Z _ | S _ | T _ | H _ | RZ _ _ =>
            simp only [routeGate, Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩
            simp [pHardwareValid, pGateHardwareValid]
          | CX a b | CZ a b | SWAP a b =>
            all_goals
              simp only [routeGate] at h1
              by_cases hab : σ₀.fwd a = σ₀.fwd b
              · simp only [beq_iff_eq.mpr hab, ite_true, Option.some.injEq, Prod.mk.injEq] at h1
                rcases h1 with ⟨rfl, rfl⟩; rfl
              · simp only [beq_false_of_ne hab, Bool.false_eq_true, ite_false] at h1
                cases hbfs : bfsPath liveEdges (σ₀.fwd a) (σ₀.fwd b) with
                | none => rw [hbfs] at h1; cases h1
                | some path =>
                  rw [hbfs] at h1
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1
                  rcases h1 with ⟨rfl, rfl⟩
                  rcases bfsPath_sound_and_shortest liveEdges (σ₀.fwd a) (σ₀.fwd b) path hbfs with
                    ⟨hvalid, hhead, hlast, hdist, _⟩
                  have hsplit := eq_dropLast_append_last hlast
                  cases hdl : dropLast path with
                  | nil =>
                    rw [hdl] at hsplit; simp at hsplit; rw [hsplit] at hhead; simp at hhead
                    exact False.elim (hab hhead.symm)
                  | cons p0 mids =>
                    have hp0 : p0 = σ₀.fwd a := by
                      rw [hdl] at hsplit; rw [hsplit] at hhead; simp at hhead; exact hhead
                    subst hp0; rw [hdl] at hsplit
                    have hvalid' : ValidPath liveEdges ((σ₀.fwd a :: mids) ++ [σ₀.fwd b]) := hsplit ▸ hvalid
                    have hdist' : allDistinct ((σ₀.fwd a :: mids) ++ [σ₀.fwd b]) = true := hsplit ▸ hdist
                    rcases allDistinct_split_last hdist' with ⟨hd_sw, hnb⟩
                    rcases validPath_swap_props hvalid' with ⟨_, hed_live, hlast_edge⟩
                    rw [pHardwareValid_append]
                    have hsw := pHardwareValid_swapEdgesCX (Angle := Angle) liveEdges _ hed_live
                    have hl : pHardwareValid liveEdges [mapPGate (QPerm.applySwaps σ₀ (swapPathEdges (σ₀.fwd a :: mids))) (PGate.CX (Angle := Angle) a b)] = true ∧
                        pHardwareValid liveEdges [mapPGate (QPerm.applySwaps σ₀ (swapPathEdges (σ₀.fwd a :: mids))) (PGate.CZ (Angle := Angle) a b)] = true ∧
                        pHardwareValid liveEdges [mapPGate (QPerm.applySwaps σ₀ (swapPathEdges (σ₀.fwd a :: mids))) (PGate.SWAP (Angle := Angle) a b)] = true := by
                      refine ⟨?_, ?_, ?_⟩ <;> (
                        simp only [pHardwareValid, List.all_cons, List.all_nil, Bool.and_true,
                          mapPGate, pGateHardwareValid, QPerm.applySwaps, QPerm.comp]
                        change isLiveEdge liveEdges
                          ((QPerm.ofSwaps (swapPathEdges (σ₀.fwd a :: mids))).fwd (σ₀.fwd a))
                          ((QPerm.ofSwaps (swapPathEdges (σ₀.fwd a :: mids))).fwd (σ₀.fwd b)) = true
                        rw [ofSwaps_swapPathEdges_start _ _ hd_sw, ofSwaps_swapPathEdges_other _ _ _ hnb]
                        exact hlast_edge)
                    simp only [mapPGate] at hl
                    first
                    | exact (Bool.and_eq_true _ _).mpr ⟨hsw, hl.1⟩
                    | exact (Bool.and_eq_true _ _).mpr ⟨hsw, hl.2.1⟩
                    | exact (Bool.and_eq_true _ _).mpr ⟨hsw, hl.2.2⟩
        simp [hok1, hok2]

/-- Whole-circuit two-qubit gate cost bound under graph diameter `D ≥ 1`. -/
theorem routeCircuit_cost_bound {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (D : Nat) (hD : 1 ≤ D)
    (hdiam : DiameterAtMost liveEdges D)
    (σ₀ : QPerm n) (c : PCircuit Angle n)
    {c' : PCircuit Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    pTwoQubitCount c' ≤ (3 * D - 2) * pTwoQubitCount c := by
  induction c generalizing σ₀ c' σ' with
  | nil =>
    simp only [routeCircuit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [pTwoQubitCount]
  | cons g gs ih =>
    simp only [routeCircuit] at h
    cases h1 : routeGate liveEdges σ₀ g with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rcases r1 with ⟨c1, σ1⟩
      rw [h1] at h; dsimp only at h
      cases h2 : routeCircuit liveEdges σ1 gs with
      | none => rw [h2] at h; cases h
      | some r2 =>
        rcases r2 with ⟨c2, σ2⟩
        rw [h2] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hb2 := ih σ1 h2
        have hb1 : pTwoQubitCount c1 ≤ (3 * D - 2) * pTwoQubitCount [g] := by
          cases g with
          | X _ | Z _ | S _ | T _ | H _ | RZ _ _ =>
            simp only [routeGate, Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩; simp [pTwoQubitCount, isPTwoQubitGate]
          | CX a b | CZ a b | SWAP a b =>
            all_goals
              simp only [routeGate] at h1
              by_cases hab : σ₀.fwd a = σ₀.fwd b
              · simp only [beq_iff_eq.mpr hab, ite_true, Option.some.injEq, Prod.mk.injEq] at h1
                rcases h1 with ⟨rfl, rfl⟩; simp [pTwoQubitCount]
              · simp only [beq_false_of_ne hab, Bool.false_eq_true, ite_false] at h1
                cases hbfs : bfsPath liveEdges (σ₀.fwd a) (σ₀.fwd b) with
                | none => rw [hbfs] at h1; cases h1
                | some path =>
                  rw [hbfs] at h1
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1
                  rcases h1 with ⟨rfl, rfl⟩
                  rcases bfsPath_sound_and_shortest liveEdges (σ₀.fwd a) (σ₀.fwd b) path hbfs with
                    ⟨_, hhead, hlast, _, hgraphdist⟩
                  have hsplit := eq_dropLast_append_last hlast
                  cases hdl : dropLast path with
                  | nil =>
                    rw [hdl] at hsplit; simp at hsplit; rw [hsplit] at hhead; simp at hhead
                    exact False.elim (hab hhead.symm)
                  | cons p0 mids =>
                    have hpath_len : path.length = mids.length + 2 := by
                      rw [hdl] at hsplit; rw [hsplit]; simp [List.length_append, List.length_cons]
                    rcases hdiam (σ₀.fwd a) (σ₀.fwd b) with ⟨k, hkD, hwk⟩
                    have hle : path.length - 1 ≤ k := hgraphdist.2 k hwk
                    rw [pTwoQubitCount_append, pTwoQubitCount_swapEdgesCX, swapPathEdges_length_eq]
                    simp only [pTwoQubitCount, isPTwoQubitGate, Nat.add_zero, Nat.mul_one]
                    omega
        rw [pTwoQubitCount_append]
        have hsplit_cnt : pTwoQubitCount (g :: gs) = pTwoQubitCount [g] + pTwoQubitCount gs := by
          cases g <;> simp [pTwoQubitCount]
        rw [hsplit_cnt, Nat.mul_add]
        exact Nat.add_le_add hb1 hb2

/-! ## 5. SWAP count for one gate: lower bound and the router's matching count -/

/-- Every swap in `swaps` acts on a live undirected coupler between distinct physical sites. -/
def SwapsHardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n))
    (swaps : List (Fin n × Fin n)) : Prop :=
  ∀ e ∈ swaps, e.1 ≠ e.2 ∧ isLiveEdge liveEdges e.1 e.2 = true

/-- One hardware-valid SWAP can decrease graph distance between `σ.fwd a` and `σ.fwd b` by at most 1. -/
private theorem swap_step_walk_back {n : Nat} {liveEdges : List (Fin n × Fin n)}
    {x y : Fin n} (hxy : x ≠ y) (hedge : isLiveEdge liveEdges x y = true)
    (σ : QPerm n) (a b : Fin n) {k : Nat}
    (hw : Walk liveEdges ((QPerm.comp (QPerm.swap x y) σ).fwd a)
                         ((QPerm.comp (QPerm.swap x y) σ).fwd b) k) :
    ∃ k', k' ≤ k + 1 ∧ Walk liveEdges (σ.fwd a) (σ.fwd b) k' := by
  have hyx : isLiveEdge liveEdges y x = true := by rw [isLiveEdge_symm]; exact hedge
  have ha_eq : (QPerm.comp (QPerm.swap x y) σ).fwd a =
      (if σ.fwd a = x then y else if σ.fwd a = y then x else σ.fwd a) := by
    change QPerm.swapFn x y (σ.fwd a) = _; exact QPerm.swapFn_eq_if x y (σ.fwd a)
  have hb_eq : (QPerm.comp (QPerm.swap x y) σ).fwd b =
      (if σ.fwd b = x then y else if σ.fwd b = y then x else σ.fwd b) := by
    change QPerm.swapFn x y (σ.fwd b) = _; exact QPerm.swapFn_eq_if x y (σ.fwd b)
  rw [ha_eq, hb_eq] at hw
  generalize hpa : σ.fwd a = pa at hw ⊢
  generalize hpb : σ.fwd b = pb at hw ⊢
  clear hpa hpb
  by_cases hax : pa = x
  · rw [hax] at hw ⊢
    simp only [ite_true] at hw
    by_cases hbx : pb = x
    · rw [hbx]; exact ⟨0, Nat.zero_le _, Walk.nil x⟩
    · by_cases hby : pb = y
      · rw [hby]; exact ⟨1, by omega, Walk.cons hxy hedge (Walk.nil y)⟩
      · simp only [hbx, hby, ite_false] at hw
        exact ⟨k + 1, Nat.le_refl _, Walk.cons hxy hedge hw⟩
  · by_cases hay : pa = y
    · rw [hay] at hw ⊢
      have hyx_ne : y ≠ x := Ne.symm hxy
      simp only [hyx_ne, ite_false, ite_true] at hw
      by_cases hbx : pb = x
      · rw [hbx]; exact ⟨1, by omega, Walk.cons hyx_ne hyx (Walk.nil x)⟩
      · by_cases hby : pb = y
        · rw [hby]; exact ⟨0, Nat.zero_le _, Walk.nil y⟩
        · simp only [hbx, hby, ite_false] at hw
          exact ⟨k + 1, Nat.le_refl _, Walk.cons hyx_ne hyx hw⟩
    · simp only [hax, hay, ite_false] at hw
      by_cases hbx : pb = x
      · rw [hbx] at hw ⊢
        simp only [ite_true] at hw
        exact ⟨k + 1, Nat.le_refl _, Walk.trans hw (Walk.cons (Ne.symm hxy) hyx (Walk.nil x))⟩
      · by_cases hby : pb = y
        · rw [hby] at hw ⊢
          have hyx_ne : y ≠ x := Ne.symm hxy
          simp only [hyx_ne, ite_false, ite_true] at hw
          exact ⟨k + 1, Nat.le_refl _, Walk.trans hw (Walk.cons hxy hedge (Walk.nil y))⟩
        · simp only [hbx, hby, ite_false] at hw
          exact ⟨k, Nat.le_succ k, hw⟩

/-- Induction over a sequence of hardware-valid SWAPs: `swaps` can reduce distance by at most `swaps.length`. -/
private theorem swaps_walk_back {n : Nat} {liveEdges : List (Fin n × Fin n)}
    (swaps : List (Fin n × Fin n)) (hvalid : SwapsHardwareValid liveEdges swaps) :
    ∀ (σ : QPerm n) (a b : Fin n) {k : Nat},
      Walk liveEdges ((QPerm.applySwaps σ swaps).fwd a) ((QPerm.applySwaps σ swaps).fwd b) k →
      ∃ k', k' ≤ k + swaps.length ∧ Walk liveEdges (σ.fwd a) (σ.fwd b) k' := by
  induction swaps with
  | nil =>
    intro σ a b k hw
    exact ⟨k, by simp, hw⟩
  | cons e rest ih =>
    rcases e with ⟨x, y⟩
    intro σ a b k hw
    have he : x ≠ y ∧ isLiveEdge liveEdges x y = true := hvalid (x, y) (List.Mem.head _)
    have hrest : SwapsHardwareValid liveEdges rest := fun e' hm => hvalid e' (List.Mem.tail _ hm)
    have h1 := ih hrest (QPerm.comp (QPerm.swap x y) σ) a b hw
    rcases h1 with ⟨k1, hk1, hw1⟩
    rcases swap_step_walk_back he.1 he.2 σ a b hw1 with ⟨k2, hk2, hw2⟩
    refine ⟨k2, ?_, hw2⟩
    simp only [List.length_cons]
    omega

/-- SWAP-routing lower bound: any hardware-valid SWAP sequence bringing distinct logical qubits
    `a ≠ b` from graph distance `d` to adjacent physical sites requires at least `d - 1` SWAPs. -/
theorem swaps_lower_bound {n : Nat} (liveEdges : List (Fin n × Fin n))
    (σ : QPerm n) (a b : Fin n) (hab : a ≠ b) (d : Nat)
    (hdist : IsGraphDist liveEdges (σ.fwd a) (σ.fwd b) d)
    (swaps : List (Fin n × Fin n)) (hvalid : SwapsHardwareValid liveEdges swaps)
    (hadj : isLiveEdge liveEdges ((QPerm.applySwaps σ swaps).fwd a)
                                 ((QPerm.applySwaps σ swaps).fwd b) = true) :
    d - 1 ≤ swaps.length := by
  have hne : (QPerm.applySwaps σ swaps).fwd a ≠ (QPerm.applySwaps σ swaps).fwd b :=
    ((QPerm.applySwaps σ swaps).fwd_ne_iff a b).mpr hab
  have hw1 : Walk liveEdges ((QPerm.applySwaps σ swaps).fwd a)
                            ((QPerm.applySwaps σ swaps).fwd b) 1 :=
    Walk.cons hne hadj (Walk.nil _)
  rcases swaps_walk_back swaps hvalid σ a b hw1 with ⟨k', hk', hwk'⟩
  have hle : d ≤ k' := hdist.2 k' hwk'
  omega

private theorem edgesDistinct_ne {n : Nat} {es : List (Fin n × Fin n)}
    (h : edgesDistinct es = true) : ∀ e ∈ es, e.1 ≠ e.2 := by
  induction es with
  | nil => intro e hm; exact False.elim (List.not_mem_nil hm)
  | cons x rest ih =>
    rcases x with ⟨u, v⟩
    simp only [edgesDistinct, Bool.and_eq_true, bne_iff_ne] at h
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1
    · exact ih h.2 e hm'

/-- Tightness of `swaps_lower_bound` for `CX`. For distinct logical qubits `a ≠ b` whose sites
    are at graph distance `d`, `routeGate` on `CX a b` succeeds. Its output is `swapEdgesCX swaps`
    followed by one `CX` on the relocated pair, where `swaps` is hardware-valid, has exactly
    `d - 1` entries and makes the pair adjacent. These are the hypotheses of `swaps_lower_bound`,
    met with equality. At three `CX` per swap the circuit has `3 * d - 2` two-qubit gates. -/
theorem routeGate_cx_optimal {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ : QPerm n) (a b : Fin n)
    (hab : a ≠ b) (d : Nat)
    (hdist : IsGraphDist liveEdges (σ.fwd a) (σ.fwd b) d) :
    ∃ (swaps : List (Fin n × Fin n)) (c1 : PCircuit Angle n),
      SwapsHardwareValid liveEdges swaps ∧ swaps.length = d - 1 ∧
      isLiveEdge liveEdges ((QPerm.applySwaps σ swaps).fwd a)
                           ((QPerm.applySwaps σ swaps).fwd b) = true ∧
      routeGate liveEdges σ (PGate.CX a b) = some (c1, QPerm.applySwaps σ swaps) ∧
      c1 = swapEdgesCX swaps ++
        [PGate.CX ((QPerm.applySwaps σ swaps).fwd a) ((QPerm.applySwaps σ swaps).fwd b)] ∧
      pTwoQubitCount c1 = 3 * d - 2 := by
  have hne : σ.fwd a ≠ σ.fwd b := (σ.fwd_ne_iff a b).mpr hab
  have hd_pos : 1 ≤ d := hdist.pos_of_ne hne
  have hsome := bfsPath_complete liveEdges (σ.fwd a) (σ.fwd b) ⟨d, hdist.1⟩
  cases hbfs : bfsPath liveEdges (σ.fwd a) (σ.fwd b) with
  | none => rw [hbfs] at hsome; cases hsome
  | some path =>
    rcases bfsPath_sound_and_shortest liveEdges (σ.fwd a) (σ.fwd b) path hbfs with
      ⟨hvalid, hhead, hlast, hdistinct, hdist_p⟩
    have hdeq : path.length - 1 = d := hdist_p.unique hdist
    have hsplit := eq_dropLast_append_last hlast
    cases hdl : dropLast path with
    | nil =>
      rw [hdl] at hsplit; simp at hsplit; rw [hsplit] at hhead; simp at hhead
      exact False.elim (hne hhead.symm)
    | cons p0 mids =>
      have hp0 : p0 = σ.fwd a := by
        rw [hdl] at hsplit; rw [hsplit] at hhead; simp at hhead; exact hhead
      subst hp0
      rw [hdl] at hsplit
      have hvalid' : ValidPath liveEdges ((σ.fwd a :: mids) ++ [σ.fwd b]) := hsplit ▸ hvalid
      have hdist' : allDistinct ((σ.fwd a :: mids) ++ [σ.fwd b]) = true := hsplit ▸ hdistinct
      rcases allDistinct_split_last hdist' with ⟨hd_sw, hnb⟩
      rcases validPath_swap_props hvalid' with ⟨hed_dist, hed_live, hlast_edge⟩
      have hpath_len : path.length = mids.length + 2 := by
        rw [hsplit]; simp [List.length_append, List.length_cons]
      have hmids : mids.length = d - 1 := by omega
      have hact_a : (QPerm.ofSwaps (swapPathEdges (σ.fwd a :: mids))).fwd (σ.fwd a) =
          pathLast (σ.fwd a) mids :=
        ofSwaps_swapPathEdges_start (σ.fwd a) mids hd_sw
      have hact_b : (QPerm.ofSwaps (swapPathEdges (σ.fwd a :: mids))).fwd (σ.fwd b) = σ.fwd b :=
        ofSwaps_swapPathEdges_other (σ.fwd a) mids (σ.fwd b) hnb
      have hrg : routeGate liveEdges σ (PGate.CX (Angle := Angle) a b) =
          some (swapEdgesCX (swapPathEdges (σ.fwd a :: mids)) ++
                [PGate.CX ((QPerm.applySwaps σ (swapPathEdges (σ.fwd a :: mids))).fwd a)
                          ((QPerm.applySwaps σ (swapPathEdges (σ.fwd a :: mids))).fwd b)],
                QPerm.applySwaps σ (swapPathEdges (σ.fwd a :: mids))) := by
        simp [routeGate, beq_false_of_ne hne, hbfs, hdl]
      refine ⟨swapPathEdges (σ.fwd a :: mids), _, ?_, ?_, ?_, hrg, rfl, ?_⟩
      · intro e hm
        exact ⟨edgesDistinct_ne hed_dist e hm, hed_live e hm⟩
      · rw [swapPathEdges_length_eq, hmids]
      · change isLiveEdge liveEdges
          ((QPerm.ofSwaps (swapPathEdges (σ.fwd a :: mids))).fwd (σ.fwd a))
          ((QPerm.ofSwaps (swapPathEdges (σ.fwd a :: mids))).fwd (σ.fwd b)) = true
        rw [hact_a, hact_b]
        exact hlast_edge
      · rw [pTwoQubitCount_append, pTwoQubitCount_swapEdgesCX, swapPathEdges_length_eq, hmids]
        simp only [pTwoQubitCount, isPTwoQubitGate, Nat.add_zero]
        omega

/-! ## 6. Light-cone lower bound for unsigned Pauli masks -/

/-- A two-qubit `Gate` acts on a listed coupler, in either orientation; one-qubit gates pass. -/
def cliffordGateHardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n)) : Gate n → Bool
  | .X _      => true
  | .Z _      => true
  | .S _      => true
  | .T _      => true
  | .H _      => true
  | .CX c t   => isLiveEdge liveEdges c t
  | .CZ a b   => isLiveEdge liveEdges a b
  | .SWAP a b => isLiveEdge liveEdges a b

/-- Every gate of a `Circuit` passes `cliffordGateHardwareValid`. -/
def cliffordCircuitHardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n)) (c : Circuit n) : Bool :=
  c.all (cliffordGateHardwareValid liveEdges)

/-- `1` for two-qubit gates (`CX`, `CZ`, `SWAP`), `0` for single-qubit gates. -/
def isTwoQubitGate {n : Nat} : Gate n → Nat
  | .X _      => 0
  | .Z _      => 0
  | .S _      => 0
  | .T _      => 0
  | .H _      => 0
  | .CX _ _   => 1
  | .CZ _ _   => 1
  | .SWAP _ _ => 1

/-- Number of two-qubit gates (`CX`, `CZ`, `SWAP`) in a `Circuit`. -/
def twoQubitGateCount {n : Nat} : Circuit n → Nat
  | [] => 0
  | g :: gs => isTwoQubitGate g + twoQubitGateCount gs

private theorem isNonTrivialAt_xor_or {a b : Bool} :
    (a || xor b a) = (a || b) := by
  cases a <;> cases b <;> rfl

/-- Single-gate light-cone expansion: a 1-qubit Clifford gate preserves support;
    a hardware-valid 2-qubit gate increases the walk-radius from `a` by at most 1. -/
private theorem conjGate_lightcone {n : Nat} (liveEdges : List (Fin n × Fin n))
    (a : Fin n) (r : Nat) (p : Pauli n)
    (hp : ∀ q, p.isNonTrivialAt q = true → ∃ k, k ≤ r ∧ Walk liveEdges a q k)
    (g : Gate n) (hg : cliffordGateHardwareValid liveEdges g = true) :
    ∀ q, (conjGate g p).isNonTrivialAt q = true →
      ∃ k, k ≤ r + isTwoQubitGate g ∧ Walk liveEdges a q k := by
  intro q hq
  cases g with
  | X _ | Z _ | T _ =>
    simpa [conjGate, isTwoQubitGate] using hp q hq
  | H u =>
    simp only [conjGate, Pauli.isNonTrivialAt] at hq
    by_cases hqu : q = u
    · subst hqu
      have hnt : p.isNonTrivialAt q = true := by
        simp only [Pauli.isNonTrivialAt]
        simp only [ite_true, Bool.or_eq_true] at hq
        rw [Bool.or_eq_true]; exact hq.symm
      simpa [isTwoQubitGate] using hp q hnt
    · simp only [hqu, ite_false] at hq
      simpa [isTwoQubitGate] using hp q hq
  | S u =>
    simp only [conjGate, Pauli.isNonTrivialAt] at hq
    by_cases hqu : q = u
    · subst hqu
      simp only [ite_true, isNonTrivialAt_xor_or] at hq
      simpa [isTwoQubitGate] using hp q hq
    · simp only [hqu, ite_false] at hq
      simpa [isTwoQubitGate] using hp q hq
  | CX u v =>
    have huv_edge : isLiveEdge liveEdges u v = true := hg
    by_cases huv : u = v
    · simp only [conjGate, huv, ite_true] at hq
      rcases hp q hq with ⟨k, hk, hw⟩
      exact ⟨k, Nat.le_succ_of_le hk, hw⟩
    · simp only [conjGate, huv, ite_false, Pauli.isNonTrivialAt] at hq
      by_cases hqv : q = v
      · subst hqv
        have hvu : q ≠ u := Ne.symm huv
        simp only [ite_true, hvu, ite_false] at hq
        by_cases hq_old : p.isNonTrivialAt q = true
        · rcases hp q hq_old with ⟨k, hk, hw⟩
          exact ⟨k, Nat.le_succ_of_le hk, hw⟩
        · have hqx : p.xMask q = false := by
            cases hx : p.xMask q
            · rfl
            · exact False.elim (hq_old (by simp [Pauli.isNonTrivialAt, hx]))
          have hqz : p.zMask q = false := by
            cases hz : p.zMask q
            · rfl
            · exact False.elim (hq_old (by simp [Pauli.isNonTrivialAt, hz]))
          rw [hqx, hqz] at hq
          have hux : p.xMask u = true := by simpa using hq
          have hu_nt : p.isNonTrivialAt u = true := by simp [Pauli.isNonTrivialAt, hux]
          rcases hp u hu_nt with ⟨k, hk, hw⟩
          exact ⟨k + 1, Nat.succ_le_succ hk, Walk.trans hw (Walk.cons huv huv_edge (Walk.nil q))⟩
      · by_cases hqu : q = u
        · subst hqu
          simp only [hqv, ite_false, ite_true] at hq
          by_cases hq_old : p.isNonTrivialAt q = true
          · rcases hp q hq_old with ⟨k, hk, hw⟩
            exact ⟨k, Nat.le_succ_of_le hk, hw⟩
          · have hqx : p.xMask q = false := by
              cases hx : p.xMask q
              · rfl
              · exact False.elim (hq_old (by simp [Pauli.isNonTrivialAt, hx]))
            have hqz : p.zMask q = false := by
              cases hz : p.zMask q
              · rfl
              · exact False.elim (hq_old (by simp [Pauli.isNonTrivialAt, hz]))
            rw [hqx, hqz] at hq
            have hvz : p.zMask v = true := by simpa using hq
            have hv_nt : p.isNonTrivialAt v = true := by simp [Pauli.isNonTrivialAt, hvz]
            rcases hp v hv_nt with ⟨k, hk, hw⟩
            have hvu_edge : isLiveEdge liveEdges v q = true := by rw [isLiveEdge_symm]; exact huv_edge
            exact ⟨k + 1, Nat.succ_le_succ hk, Walk.trans hw (Walk.cons (Ne.symm huv) hvu_edge (Walk.nil q))⟩
        · simp only [hqv, hqu, ite_false] at hq
          rcases hp q hq with ⟨k, hk, hw⟩
          exact ⟨k, Nat.le_succ_of_le hk, hw⟩
  | CZ u v =>
    have huv_edge : isLiveEdge liveEdges u v = true := hg
    by_cases huv : u = v
    · simp only [conjGate, huv, ite_true] at hq
      rcases hp q hq with ⟨k, hk, hw⟩
      exact ⟨k, Nat.le_succ_of_le hk, hw⟩
    · simp only [conjGate, huv, ite_false, Pauli.isNonTrivialAt] at hq
      by_cases hqu : q = u
      · subst hqu
        simp only [ite_true] at hq
        by_cases hq_old : p.isNonTrivialAt q = true
        · rcases hp q hq_old with ⟨k, hk, hw⟩
          exact ⟨k, Nat.le_succ_of_le hk, hw⟩
        · have hqx : p.xMask q = false := by
            cases hx : p.xMask q
            · rfl
            · exact False.elim (hq_old (by simp [Pauli.isNonTrivialAt, hx]))
          have hqz : p.zMask q = false := by
            cases hz : p.zMask q
            · rfl
            · exact False.elim (hq_old (by simp [Pauli.isNonTrivialAt, hz]))
          rw [hqx, hqz] at hq
          have hvx : p.xMask v = true := by simpa using hq
          have hv_nt : p.isNonTrivialAt v = true := by simp [Pauli.isNonTrivialAt, hvx]
          rcases hp v hv_nt with ⟨k, hk, hw⟩
          have hvu_edge : isLiveEdge liveEdges v q = true := by rw [isLiveEdge_symm]; exact huv_edge
          exact ⟨k + 1, Nat.succ_le_succ hk, Walk.trans hw (Walk.cons (Ne.symm huv) hvu_edge (Walk.nil q))⟩
      · by_cases hqv : q = v
        · subst hqv
          simp only [hqu, ite_false, ite_true] at hq
          by_cases hq_old : p.isNonTrivialAt q = true
          · rcases hp q hq_old with ⟨k, hk, hw⟩
            exact ⟨k, Nat.le_succ_of_le hk, hw⟩
          · have hqx : p.xMask q = false := by
              cases hx : p.xMask q
              · rfl
              · exact False.elim (hq_old (by simp [Pauli.isNonTrivialAt, hx]))
            have hqz : p.zMask q = false := by
              cases hz : p.zMask q
              · rfl
              · exact False.elim (hq_old (by simp [Pauli.isNonTrivialAt, hz]))
            rw [hqx, hqz] at hq
            have hux : p.xMask u = true := by simpa using hq
            have hu_nt : p.isNonTrivialAt u = true := by simp [Pauli.isNonTrivialAt, hux]
            rcases hp u hu_nt with ⟨k, hk, hw⟩
            exact ⟨k + 1, Nat.succ_le_succ hk, Walk.trans hw (Walk.cons huv huv_edge (Walk.nil q))⟩
        · simp only [hqu, hqv, ite_false] at hq
          rcases hp q hq with ⟨k, hk, hw⟩
          exact ⟨k, Nat.le_succ_of_le hk, hw⟩
  | SWAP u v =>
    have huv_edge : isLiveEdge liveEdges u v = true := hg
    by_cases huv : u = v
    · subst huv
      have hnt : p.isNonTrivialAt q = true := by
        simp only [conjGate, Pauli.isNonTrivialAt] at hq
        by_cases hqu : q = u
        · subst hqu; simpa [Pauli.isNonTrivialAt] using hq
        · simpa [hqu, Pauli.isNonTrivialAt] using hq
      rcases hp q hnt with ⟨k, hk, hw⟩
      exact ⟨k, Nat.le_succ_of_le hk, hw⟩
    · simp only [conjGate, Pauli.isNonTrivialAt] at hq
      by_cases hqu : q = u
      · subst hqu
        simp only [ite_true] at hq
        rcases hp v hq with ⟨k, hk, hw⟩
        have hvu_edge : isLiveEdge liveEdges v q = true := by rw [isLiveEdge_symm]; exact huv_edge
        exact ⟨k + 1, Nat.succ_le_succ hk, Walk.trans hw (Walk.cons (Ne.symm huv) hvu_edge (Walk.nil q))⟩
      · by_cases hqv : q = v
        · subst hqv
          simp only [hqu, ite_false, ite_true] at hq
          rcases hp u hq with ⟨k, hk, hw⟩
          exact ⟨k + 1, Nat.succ_le_succ hk, Walk.trans hw (Walk.cons huv huv_edge (Walk.nil q))⟩
        · simp only [hqu, hqv, ite_false] at hq
          rcases hp q hq with ⟨k, hk, hw⟩
          exact ⟨k, Nat.le_succ_of_le hk, hw⟩

private theorem conjCircuit_lightcone {n : Nat} (liveEdges : List (Fin n × Fin n))
    (a : Fin n) (c : Circuit n) (hc : cliffordCircuitHardwareValid liveEdges c = true) :
    ∀ (r : Nat) (p : Pauli n),
      (∀ q, p.isNonTrivialAt q = true → ∃ k, k ≤ r ∧ Walk liveEdges a q k) →
      ∀ q, (conjCircuit c p).isNonTrivialAt q = true →
        ∃ k, k ≤ r + twoQubitGateCount c ∧ Walk liveEdges a q k := by
  induction c with
  | nil =>
    intro r p hp q hq
    simpa [conjCircuit, twoQubitGateCount] using hp q hq
  | cons g gs ih =>
    intro r p hp q hq
    simp only [cliffordCircuitHardwareValid, List.all_cons, Bool.and_eq_true] at hc
    have hstep := conjGate_lightcone liveEdges a r p hp g hc.1
    have hrest := ih hc.2 _ (conjGate g p) hstep q hq
    rcases hrest with ⟨k, hk, hw⟩
    refine ⟨k, ?_, hw⟩
    simp only [twoQubitGateCount]
    omega

/-- Light-cone lower bound for unsigned Pauli masks. If a hardware-valid circuit `c` in the
    `Gate` syntax takes a Pauli supported on site `a` to one with support on site `b`, at graph
    distance `d` from `a`, then `c` contains at least `d` two-qubit gates. The statement is about
    `conjCircuit` and the fixed site `b`. The hypothesis `_hcliff` restricts it to circuits on
    which `conjGate` is Clifford conjugation; the proof does not use it, because the `T` branch
    of `conjGate` is the identity on masks. -/
theorem clifford_lightcone_lower_bound {n : Nat} (liveEdges : List (Fin n × Fin n))
    (c : Circuit n) (_hcliff : isCliffordCircuit c = true)
    (hc : cliffordCircuitHardwareValid liveEdges c = true)
    (a b : Fin n) (d : Nat) (hdist : IsGraphDist liveEdges a b d)
    (p : Pauli n) (hsupp : ∀ q, p.isNonTrivialAt q = true → q = a)
    (hreach : (conjCircuit c p).isNonTrivialAt b = true) :
    d ≤ twoQubitGateCount c := by
  have hp0 : ∀ q, p.isNonTrivialAt q = true → ∃ k, k ≤ 0 ∧ Walk liveEdges a q k := by
    intro q hq
    have := hsupp q hq; subst this
    exact ⟨0, Nat.le_refl 0, Walk.nil q⟩
  rcases conjCircuit_lightcone liveEdges a c hc 0 p hp0 b hreach with ⟨k, hk, hwk⟩
  have hdk : d ≤ k := hdist.2 k hwk
  omega

end QuantumJIT
