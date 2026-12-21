module

/-!
# Quantum circuit routing and single-ancilla faults

The fourteen statements in `Registered` are the comparison targets, in three groups.

**A. Fixed routes (three statements).** A route may change where qubits end up, so we compare
every output amplitude after applying the declared permutation. The paths are hypotheses with
distinct vertices.

**B. A breadth-first router (nine statements).** `routeCircuit` chooses the paths itself. Its
search returns shortest paths; it succeeds on a connected graph; its output agrees with the
input circuit up to the returned permutation and uses only listed couplers; and its two-qubit
gate count is bounded in terms of the diameter. For one gate between distinct qubits at graph
distance `d`, any hardware-valid SWAP list that makes them adjacent has at least `d - 1`
entries, and for `CX` the router matches this bound with equality (`3 * d - 2` two-qubit
gates). The router is greedy: no statement says its whole-circuit output is optimal. The last
statement is a light-cone bound for the Pauli masks of `conjCircuit` on the `Gate` syntax.
That is a separate model, and nothing here relates `conjCircuit` to `evalPCircuit` or to
`routeCircuit`.

**C. One stabilizer extraction (two statements).** For each of two weight-six checks we compare
two orders of extraction. We track Pauli masks without signs and minimize residual data weight
over four local gauge elements. These are single-check results. They make no claim about a
decoder, the distance of a repeated circuit, or device noise.

Amplitude statements hold for every `PhaseModel`, a structure of assumed phase laws. The
library constructs one instance, with eight phases (`PhaseModel.cliffordT`).

Seven further statements, on a packed coupling table and on symbolic gate counts, are compared
by a second configuration (`SupportingChallenge.lean`, `comparator.supporting.json`).
-/

@[expose] public section

namespace QuantumJIT

/-- Computational basis state of `n` qubits: maps each qubit `Fin n` to `Bool`. -/
abbrev Basis (n : Nat) := Fin n → Bool

/-- Update qubit `q` in basis state `b` to value `v`. -/
def setBit {n : Nat} (b : Basis n) (q : Fin n) (v : Bool) : Basis n :=
  fun i => if i = q then v else b i

/-- Flip qubit `q` in basis state `b`. -/
def flipBit {n : Nat} (b : Basis n) (q : Fin n) : Basis n := setBit b q (!(b q))

/-- Swap qubits `p` and `q` in basis state `b`. -/
def swapBits {n : Nat} (b : Basis n) (p q : Fin n) : Basis n :=
  fun i => if i = p then b q else if i = q then b p else b i

/-- Universal Clifford+T + SWAP gate set on `n` qubits. -/
inductive Gate (n : Nat) where
  | X    (q : Fin n)
  | Z    (q : Fin n)
  | S    (q : Fin n)
  | T    (q : Fin n)
  | H    (q : Fin n)
  | CX   (c t : Fin n)
  | CZ   (a b : Fin n)
  | SWAP (a b : Fin n)
  deriving DecidableEq, Repr

/-- A quantum circuit is a list of gates applied left-to-right. -/
abbrev Circuit (n : Nat) := List (Gate n)

/-- Decidable check that qubit `x` does not appear in list `qs`. -/
def notIn {n : Nat} (x : Fin n) : List (Fin n) → Bool
  | [] => true
  | q :: qs => (x != q) && notIn x qs

/-- Decidable check that all qubits in `qs` are pairwise distinct. -/
def allDistinct {n : Nat} : List (Fin n) → Bool
  | [] => true
  | q :: qs => notIn q qs && allDistinct qs

/-- Operations and identities assumed for phase gates and amplitudes. No continuity axiom is required. -/
structure PhaseModel where
  Angle     : Type
  zeroAngle : Angle
  addAngle  : Angle → Angle → Angle
  negAngle  : Angle → Angle
  Amp       : Type
  add       : Amp → Amp → Amp
  sub       : Amp → Amp → Amp
  mul       : Amp → Amp → Amp
  one       : Amp
  negOne    : Amp
  imgI      : Amp
  omega     : Amp
  invSqrt2  : Amp
  phase     : Angle → Amp
  -- Multiplicative commutative monoid laws
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm  : ∀ x y, mul x y = mul y x
  one_mul   : ∀ x, mul one x = x
  -- Phase homomorphism laws (e^{i(a+b)/2} = e^{ia/2} e^{ib/2}, e^0 = 1, e^{-ia/2} e^{ia/2} = 1)
  phase_zero    : phase zeroAngle = one
  phase_add     : ∀ a b, phase (addAngle a b) = mul (phase a) (phase b)
  phase_neg_mul : ∀ a, mul (phase (negAngle a)) (phase a) = one
  negAngle_add  : ∀ a b, negAngle (addAngle a b) = addAngle (negAngle a) (negAngle b)
  negAngle_neg  : ∀ a, negAngle (negAngle a) = a
  -- Clifford+T algebraic laws
  omega_sq       : mul omega omega = imgI
  imgI_sq        : mul imgI imgI = negOne
  negOne_sq      : mul negOne negOne = one
  add_comm       : ∀ u v, add u v = add v u
  sub_swap_neg   : ∀ u v, sub u v = mul negOne (sub v u)
  hadamard_plus  : ∀ u v,
    mul invSqrt2 (add (mul invSqrt2 (add u v)) (mul invSqrt2 (sub u v))) = u
  hadamard_minus : ∀ u v,
    mul invSqrt2 (sub (mul invSqrt2 (add u v)) (mul invSqrt2 (sub u v))) = v

/-- Symbolic gates indexed by a qubit register and an angle type. -/
inductive PGate (Angle : Type) (n : Nat) where
  | X    (q : Fin n)
  | Z    (q : Fin n)
  | S    (q : Fin n)
  | T    (q : Fin n)
  | H    (q : Fin n)
  | RZ   (q : Fin n) (θ : Angle)
  | CX   (c t : Fin n)
  | CZ   (a b : Fin n)
  | SWAP (a b : Fin n)
  deriving DecidableEq, Repr

/-- A parametric quantum circuit is a list of gates applied left-to-right. -/
abbrev PCircuit (Angle : Type) (n : Nat) := List (PGate Angle n)

/-- Exact `n`-qubit quantum state vector over `M.Amp`. -/
abbrev PState (M : PhaseModel) (n : Nat) := Basis n → M.Amp

/-- Amplitude update for one gate. The two branches of `RZ` multiply by the phase at the negated and original angle, respectively. -/
def evalPGate (M : PhaseModel) {n : Nat} (g : PGate M.Angle n) (ψ : PState M n) : PState M n :=
  match g with
  | .X q => fun b => ψ (flipBit b q)
  | .Z q => fun b => if b q then M.mul M.negOne (ψ b) else ψ b
  | .S q => fun b => if b q then M.mul M.imgI (ψ b) else ψ b
  | .T q => fun b => if b q then M.mul M.omega (ψ b) else ψ b
  | .H q => fun b =>
      let u := ψ (setBit b q false)
      let v := ψ (setBit b q true)
      if b q then M.mul M.invSqrt2 (M.sub u v)
             else M.mul M.invSqrt2 (M.add u v)
  | .RZ q θ => fun b =>
      if b q then M.mul (M.phase θ) (ψ b)
             else M.mul (M.phase (M.negAngle θ)) (ψ b)
  | .CX c t => fun b =>
      if c = t then ψ b
      else if b c then ψ (flipBit b t) else ψ b
  | .CZ a bq => fun b =>
      if a = bq then ψ b
      else if b a && b bq then M.mul M.negOne (ψ b) else ψ b
  | .SWAP a bq => fun b => ψ (swapBits b a bq)

/-- Apply the symbolic gate updates in list order. -/
def evalPCircuit (M : PhaseModel) {n : Nat} : PCircuit M.Angle n → PState M n → PState M n
  | [], ψ => ψ
  | g :: gs, ψ => evalPCircuit M gs (evalPGate M g ψ)

/-- Baseline linear-scan hardware coupling-map validity for parametric circuits. -/
def pGateHardwareValid {Angle : Type} {n : Nat} (liveEdges : List (Fin n × Fin n)) :
    PGate Angle n → Bool
  | .CX c t   => liveEdges.any (fun e => (e.1 == c && e.2 == t) || (e.1 == t && e.2 == c))
  | .CZ a b   => liveEdges.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))
  | .SWAP a b => liveEdges.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))
  | _         => true

/-- Check every two-qubit gate against the undirected edge list. -/
def pHardwareValid {Angle : Type} {n : Nat} (liveEdges : List (Fin n × Fin n))
    (c : PCircuit Angle n) : Bool :=
  c.all (pGateHardwareValid liveEdges)

/-- Pointwise equality of two `n`-qubit parametric quantum states. -/
def PStateEq {M : PhaseModel} {n : Nat} (ψ φ : PState M n) : Prop := ∀ b : Basis n, ψ b = φ b

infix:50 " ≈ₚ " => PStateEq

/-- Exact bijective qubit permutation on `n` qubits:
    `fwd` maps each logical qubit to its current physical qubit; `inv` is its exact inverse. -/
structure QPerm (n : Nat) where
  fwd     : Fin n → Fin n
  inv     : Fin n → Fin n
  inv_fwd : ∀ i : Fin n, inv (fwd i) = i
  fwd_inv : ∀ i : Fin n, fwd (inv i) = i

namespace QPerm

/-- Composition of layouts: `(comp τ σ).fwd i = τ.fwd (σ.fwd i)`. -/
def comp {n : Nat} (τ σ : QPerm n) : QPerm n where
  fwd     := fun i => τ.fwd (σ.fwd i)
  inv     := fun i => σ.inv (τ.inv i)
  inv_fwd := fun i => by rw [τ.inv_fwd, σ.inv_fwd]
  fwd_inv := fun i => by rw [σ.fwd_inv, τ.fwd_inv]

/-- Exchange two qubit indices and leave all others fixed. -/
def swapFn {n : Nat} (a b i : Fin n) : Fin n :=
  if Nat.beq i.val a.val then b else if Nat.beq i.val b.val then a else i

/-- `swapFn` written with propositional equality tests on `Fin n`. -/
theorem swapFn_eq_if {n : Nat} (a b i : Fin n) :
    swapFn a b i = (if i = a then b else if i = b then a else i) := by
  unfold swapFn
  by_cases ha : i = a
  · subst ha; simp [Nat.beq_refl]
  · have hna : Nat.beq i.val a.val = false := by
      cases h : Nat.beq i.val a.val
      · rfl
      · exact False.elim (ha (Fin.ext (Nat.eq_of_beq_eq_true h)))
    by_cases hb : i = b
    · subst hb; simp [ha, hna, Nat.beq_refl]
    · have hnb : Nat.beq i.val b.val = false := by
        cases h : Nat.beq i.val b.val
        · rfl
        · exact False.elim (hb (Fin.ext (Nat.eq_of_beq_eq_true h)))
      simp [ha, hb, hna, hnb]

/-- Exchanging `a` and `b` twice returns every index. Used for the inverse laws of `QPerm`. -/
theorem swapFn_involutive {n : Nat} (a b i : Fin n) :
    swapFn a b (swapFn a b i) = i := by
  rw [swapFn_eq_if, swapFn_eq_if]
  by_cases ha : i = a
  · subst ha
    by_cases hab : i = b
    · subst hab; simp
    · simp [Ne.symm hab]
  · by_cases hb : i = b
    · subst hb; simp [ha]
    · simp [ha, hb]

/-- Fast tail-recursive forward action of a list of physical transpositions `(a, b)`. -/
def swapListFwd {n : Nat} : List (Fin n × Fin n) → Fin n → Fin n
  | [], i => i
  | (a, b) :: rest, i => swapListFwd rest (swapFn a b i)

/-- Inverse action of a list of physical transpositions `(a, b)`. -/
def swapListInv {n : Nat} : List (Fin n × Fin n) → Fin n → Fin n
  | [], i => i
  | (a, b) :: rest, i => swapFn a b (swapListInv rest i)

/-- `swapListInv edges` undoes `swapListFwd edges`. -/
theorem swapListInv_fwd {n : Nat} (edges : List (Fin n × Fin n)) (i : Fin n) :
    swapListInv edges (swapListFwd edges i) = i := by
  induction edges generalizing i with
  | nil => rfl
  | cons p rest ih =>
    simp only [swapListFwd, swapListInv, ih, swapFn_involutive]

/-- `swapListFwd edges` undoes `swapListInv edges`. -/
theorem swapListFwd_inv {n : Nat} (edges : List (Fin n × Fin n)) (i : Fin n) :
    swapListFwd edges (swapListInv edges i) = i := by
  induction edges generalizing i with
  | nil => rfl
  | cons p rest ih =>
    simp only [swapListFwd, swapListInv, swapFn_involutive, ih]

/-- Permutation induced by an ordered list of transpositions. -/
def ofSwaps {n : Nat} (edges : List (Fin n × Fin n)) : QPerm n where
  fwd     := swapListFwd edges
  inv     := swapListInv edges
  inv_fwd := swapListInv_fwd edges
  fwd_inv := swapListFwd_inv edges

/-- The layout after the transpositions `edges` act, in list order, on the sites of `σ`. -/
def applySwaps {n : Nat} (σ : QPerm n) (edges : List (Fin n × Fin n)) : QPerm n :=
  comp (ofSwaps edges) σ

end QPerm

/-- Read each logical bit from its assigned physical site. -/
def permuteBasis {n : Nat} (σ : QPerm n) (b : Basis n) : Basis n :=
  fun i => b (σ.fwd i)

/-- Relabel the input of the amplitude function according to the placement. -/
def permuteState {M : PhaseModel} {n : Nat} (σ : QPerm n) (ψ : PState M n) : PState M n :=
  fun b => ψ (permuteBasis σ b)

/-- Pointwise equality of output amplitudes after relabeling, for every input state. -/
def PCircuitEquivPerm (M : PhaseModel) {n : Nat}
    (c1 c2 : PCircuit M.Angle n) (σ : QPerm n) : Prop :=
  ∀ ψ : PState M n, evalPCircuit M c2 ψ ≈ₚ permuteState σ (evalPCircuit M c1 ψ)

/-- Physical 3-CNOT SWAP circuit `[CX a b, CX b a, CX a b]`. -/
def swapCX {Angle : Type} {n : Nat} (a b : Fin n) : PCircuit Angle n :=
  [PGate.CX a b, PGate.CX b a, PGate.CX a b]

/-- Expand a list of physical edges `(a, b)` into consecutive 3-CNOT SWAPs. -/
def swapEdgesCX {Angle : Type} {n : Nat} : List (Fin n × Fin n) → PCircuit Angle n
  | [] => []
  | (a, b) :: rest => swapCX a b ++ swapEdgesCX rest

/-- Convert a vertex path `[p₀, p₁, ..., pₘ]` into consecutive swap edges `[(p₀, p₁), ..., (pₘ₋₁, pₘ)]`. -/
def swapPathEdges {n : Nat} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: swapPathEdges (b :: rest)

/-- Final vertex of non-empty path `a :: mids`. -/
def pathLast {n : Nat} (a : Fin n) : List (Fin n) → Fin n
  | [] => a
  | b :: rest => pathLast b rest

/-- Move the control along its path, then apply a CNOT to the target. -/
def onewayCX {Angle : Type} {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n) :
    PCircuit Angle n :=
  swapEdgesCX (swapPathEdges (a :: mids)) ++ [PGate.CX (pathLast a mids) c]

/-- Decidable check that two vertex lists are pairwise disjoint. -/
def listsDisjoint {n : Nat} : List (Fin n) → List (Fin n) → Bool
  | [], _ => true
  | x :: xs, ys => notIn x ys && listsDisjoint xs ys

/-- Concatenate the two endpoint paths, expressed as transpositions. -/
def mitmSwapEdges {n : Nat} (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) : List (Fin n × Fin n) :=
  swapPathEdges (a :: leftMids) ++ swapPathEdges (c :: rightMids)

/-- Move both endpoints and apply a CNOT at the two final sites. -/
def mitmCX {Angle : Type} {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n)) :
    PCircuit Angle n :=
  swapEdgesCX (mitmSwapEdges a leftMids c rightMids) ++
    [PGate.CX (pathLast a leftMids) (pathLast c rightMids)]

/-- Move both endpoints and apply the three-gate phase gadget. -/
def mitmZZ {Angle : Type} {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n)) (θ : Angle) :
    PCircuit Angle n :=
  swapEdgesCX (mitmSwapEdges a leftMids c rightMids) ++
    [PGate.CX (pathLast a leftMids) (pathLast c rightMids),
     PGate.RZ (pathLast c rightMids) θ,
     PGate.CX (pathLast a leftMids) (pathLast c rightMids)]

/-! ## Coupling graph, breadth-first search and the router

`routeGate`, `routeCircuit` and `isPTwoQubitGate` use `casesOn` where one would write `match`, so
that this file and the library elaborate to the same terms. The arguments of `PGate.casesOn`
follow the constructor order `X, Z, S, T, H, RZ, CX, CZ, SWAP`. -/

/-- `(u, v)` or `(v, u)` occurs in `liveEdges`: the test used by `pGateHardwareValid`. -/
def isLiveEdge {n : Nat} (liveEdges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  liveEdges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- `Walk liveEdges u v k`: a walk of `k` steps from `u` to `v`, each step between two
    different sites joined by a listed coupler. -/
inductive Walk {n : Nat} (liveEdges : List (Fin n × Fin n)) : Fin n → Fin n → Nat → Prop where
  | nil (u : Fin n) : Walk liveEdges u u 0
  | cons {u w v : Fin n} {k : Nat}
      (hne : u ≠ w)
      (hedge : isLiveEdge liveEdges u w = true)
      (rest : Walk liveEdges w v k) :
      Walk liveEdges u v (k + 1)

/-- `d` is the graph distance from `u` to `v`: a walk of `d` steps exists and none is shorter. -/
def IsGraphDist {n : Nat} (liveEdges : List (Fin n × Fin n)) (u v : Fin n) (d : Nat) : Prop :=
  Walk liveEdges u v d ∧ ∀ k, Walk liveEdges u v k → d ≤ k

/-- Every pair of the `n` sites is joined by a walk. A site with no coupler makes this false. -/
def Connected {n : Nat} (liveEdges : List (Fin n × Fin n)) : Prop :=
  ∀ u v : Fin n, ∃ k, Walk liveEdges u v k

/-- Every pair of sites is joined by a walk of at most `D` steps. -/
def DiameterAtMost {n : Nat} (liveEdges : List (Fin n × Fin n)) (D : Nat) : Prop :=
  ∀ u v : Fin n, ∃ k, k ≤ D ∧ Walk liveEdges u v k

/-- A nonempty vertex list whose consecutive entries are different sites joined by a listed
    coupler. -/
inductive ValidPath {n : Nat} (liveEdges : List (Fin n × Fin n)) : List (Fin n) → Prop where
  | single (a : Fin n) : ValidPath liveEdges [a]
  | cons {a b : Fin n} {rest : List (Fin n)}
      (hne : a ≠ b) (hedge : isLiveEdge liveEdges a b = true)
      (tail : ValidPath liveEdges (b :: rest)) :
      ValidPath liveEdges (a :: b :: rest)

/-- Expand vertex `w`, reached by `path`. Scan the edge list; each edge at `w` whose other
    endpoint is not `w` and not yet in `visited` marks that endpoint visited and adds it to
    `acc` with the path extended by it. -/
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

/-- Apply `bfsExpandVertex` to each frontier entry `(vertex, path)` in order, threading
    `visited` and the next frontier `acc`. -/
def bfsExpandFrontier {n : Nat} (liveEdges : List (Fin n × Fin n)) :
    List (Fin n × List (Fin n)) → List (Fin n) → List (Fin n × List (Fin n)) →
    List (Fin n) × List (Fin n × List (Fin n))
  | [], visited, acc => (visited, acc)
  | (w, path) :: rest, visited, acc =>
    let (visited', acc') := bfsExpandVertex w path liveEdges visited acc
    bfsExpandFrontier liveEdges rest visited' acc'

/-- The path stored with the first frontier entry whose vertex is `target`, if there is one. -/
def bfsFindTarget {n : Nat} (target : Fin n) : List (Fin n × List (Fin n)) → Option (List (Fin n))
  | [] => none
  | (w, path) :: rest => if w == target then some path else bfsFindTarget target rest

/-- Breadth-first search by layers. Return the stored path if `target` is in the frontier;
    otherwise expand to the next layer, at most `fuel` times. -/
def bfsLoop {n : Nat} (liveEdges : List (Fin n × Fin n)) (target : Fin n) :
    Nat → List (Fin n) → List (Fin n × List (Fin n)) → Option (List (Fin n))
  | 0, _, frontier => bfsFindTarget target frontier
  | fuel + 1, visited, frontier =>
    match bfsFindTarget target frontier with
    | some p => some p
    | none =>
      let (visited', nextFrontier) := bfsExpandFrontier liveEdges frontier visited []
      bfsLoop liveEdges target fuel visited' nextFrontier

/-- Breadth-first search from `src` for `dst` with `n` layers of fuel. Returns a vertex list
    from `src` to `dst`, or `none`. -/
def bfsPath {n : Nat} (liveEdges : List (Fin n × Fin n)) (src dst : Fin n) : Option (List (Fin n)) :=
  bfsLoop liveEdges dst n [src] [(src, [src])]

/-- Remove the last element of a list. -/
def dropLast {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: xs => x :: dropLast xs

/-- Route one gate under layout `σ`, where logical qubit `i` sits at site `σ.fwd i`. A one-qubit
    gate moves to its site. For `CX`, `CZ` or `SWAP` on logical `a`, `b`: if the two sites
    coincide, which happens only for `a = b`, where `evalPGate` is the identity, emit nothing.
    Otherwise take the `bfsPath` between the sites, swap the first qubit along it as far as the
    vertex before the last (three `CX` per swap), apply the gate at the new sites and return the
    new layout. The result is `none` when no path exists. -/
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

/-- Route the gates in order with `routeGate`, carrying the layout forward. Returns the routed
    circuit and the final layout, or `none` if some gate cannot be routed. -/
def routeCircuit {Angle : Type} {n : Nat} (liveEdges : List (Fin n × Fin n))
    (σ₀ : QPerm n) : PCircuit Angle n → Option (PCircuit Angle n × QPerm n)
  | [] => some ([], σ₀)
  | g :: gs =>
    Option.casesOn (motive := fun _ => Option (PCircuit Angle n × QPerm n))
      (routeGate liveEdges σ₀ g) none (fun r1 =>
        Option.casesOn (motive := fun _ => Option (PCircuit Angle n × QPerm n))
          (routeCircuit liveEdges r1.2 gs) none (fun r2 =>
            some (r1.1 ++ r2.1, r2.2)))

/-- `1` for `CX`, `CZ` and `SWAP`; `0` for the one-qubit gates. -/
def isPTwoQubitGate {Angle : Type} {n : Nat} (g : PGate Angle n) : Nat :=
  PGate.casesOn (motive := fun _ => Nat) g
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ => 0)
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)

/-- Number of `CX`, `CZ` and `SWAP` gates. Each inserted routing swap counts three, since
    `swapCX` expands to three `CX` gates; a `SWAP` gate in the input circuit counts one. -/
def pTwoQubitCount {Angle : Type} {n : Nat} : PCircuit Angle n → Nat
  | [] => 0
  | g :: gs => isPTwoQubitGate g + pTwoQubitCount gs

/-- Every entry of `swaps` joins two different sites along a listed coupler. -/
def SwapsHardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n))
    (swaps : List (Fin n × Fin n)) : Prop :=
  ∀ e ∈ swaps, e.1 ≠ e.2 ∧ isLiveEdge liveEdges e.1 e.2 = true

/-- Unsigned symplectic `n`-qubit Pauli operator (`xMask` and `zMask` over `Fin n`).
    At qubit `q`: `(false, false) = I`, `(true, false) = X`, `(false, true) = Z`, `(true, true) = Y`. -/
structure Pauli (n : Nat) where
  xMask : Fin n → Bool
  zMask : Fin n → Bool

namespace Pauli

/-- Identity Pauli operator `I^{⊗ n}`. -/
def id (n : Nat) : Pauli n := ⟨fun _ => false, fun _ => false⟩

/-- Single-qubit `X_q`. -/
def singleX {n : Nat} (q : Fin n) : Pauli n := ⟨fun i => i == q, fun _ => false⟩

/-- Single-qubit `Z_q`. -/
def singleZ {n : Nat} (q : Fin n) : Pauli n := ⟨fun _ => false, fun i => i == q⟩

/-- Single-qubit `Y_q` (symplectic representation: both `X` and `Z` set on `q`). -/
def singleY {n : Nat} (q : Fin n) : Pauli n := ⟨fun i => i == q, fun i => i == q⟩

/-- Pure-`X` Pauli operator supported on a list of qubits `qs` (XOR-accumulated). -/
def ofXSupport {n : Nat} : List (Fin n) → Pauli n
  | [] => Pauli.id n
  | q :: qs =>
    let rest := ofXSupport qs
    ⟨fun i => xor (i == q) (rest.xMask i), rest.zMask⟩

/-- Pure-`Z` Pauli operator supported on a list of qubits `qs` (XOR-accumulated). -/
def ofZSupport {n : Nat} : List (Fin n) → Pauli n
  | [] => Pauli.id n
  | q :: qs =>
    let rest := ofZSupport qs
    ⟨rest.xMask, fun i => xor (i == q) (rest.zMask i)⟩

/-- Symplectic Pauli multiplication (bitwise XOR on `xMask` and `zMask`). -/
def mul {n : Nat} (p q : Pauli n) : Pauli n :=
  ⟨fun i => xor (p.xMask i) (q.xMask i), fun i => xor (p.zMask i) (q.zMask i)⟩

/-- Whether Pauli `p` acts non-trivially (`X`, `Y`, or `Z`) on qubit `q`. -/
def isNonTrivialAt {n : Nat} (p : Pauli n) (q : Fin n) : Bool := p.xMask q || p.zMask q

/-- Clear qubit `q` from Pauli `p` (sets `q` to `I`, e.g. to extract data-qubit support). -/
def clearQubit {n : Nat} (p : Pauli n) (q : Fin n) : Pauli n :=
  ⟨fun i => if i = q then false else p.xMask i,
   fun i => if i = q then false else p.zMask i⟩

/-- Clear all qubits in `qs` from Pauli `p`. -/
def clearQubits {n : Nat} (p : Pauli n) : List (Fin n) → Pauli n
  | [] => p
  | q :: qs => clearQubits (p.clearQubit q) qs

/-- Compare both masks on the first `k` sites. -/
def eqBoolAux {n : Nat} (p q : Pauli n) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
    let i : Fin n := ⟨k, hk⟩
    (p.xMask i == q.xMask i) && (p.zMask i == q.zMask i) &&
      eqBoolAux p q k (Nat.le_of_lt hk)

/-- Compare Pauli masks on the entire register, ignoring phase. -/
def eqBool {n : Nat} (p q : Pauli n) : Bool := eqBoolAux p q n (Nat.le_refl n)

/-- `==` on unsigned Pauli masks is `eqBool`: equal X and Z bits at every site. -/
instance {n : Nat} : BEq (Pauli n) where
  beq := eqBool

/-- Count nonidentity factors among the first `k` sites. -/
def weightAux {n : Nat} (p : Pauli n) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    let i : Fin n := ⟨k, hk⟩
    (if p.isNonTrivialAt i then 1 else 0) + weightAux p k (Nat.le_of_lt hk)

/-- Hamming weight (number of qubits where `p` acts as `X`, `Y`, or `Z`). -/
def weight {n : Nat} (p : Pauli n) : Nat := weightAux p n (Nat.le_refl n)

end Pauli

/-- Decidable check that a gate belongs to the Clifford group (`X, Z, S, H, CX, CZ, SWAP`). -/
def isCliffordGate {n : Nat} : Gate n → Bool
  | .T _ => false
  | _    => true

/-- Decidable check that every gate in a circuit is Clifford. -/
def isCliffordCircuit {n : Nat} (c : Circuit n) : Bool := c.all isCliffordGate

/-- Update Pauli masks under Clifford conjugation. The T branch is a placeholder excluded by the Clifford check. -/
def conjGate {n : Nat} (g : Gate n) (p : Pauli n) : Pauli n :=
  match g with
  | .X _ => p
  | .Z _ => p
  | .T _ => p
  | .H q =>
    ⟨fun i => if i = q then p.zMask q else p.xMask i,
     fun i => if i = q then p.xMask q else p.zMask i⟩
  | .S q =>
    ⟨p.xMask,
     fun i => if i = q then xor (p.zMask q) (p.xMask q) else p.zMask i⟩
  | .CX c t =>
    if c = t then p
    else
      ⟨fun i => if i = t then xor (p.xMask t) (p.xMask c) else p.xMask i,
       fun i => if i = c then xor (p.zMask c) (p.zMask t) else p.zMask i⟩
  | .CZ a b =>
    if a = b then p
    else
      ⟨p.xMask,
       fun i => if i = a then xor (p.zMask a) (p.xMask b)
                else if i = b then xor (p.zMask b) (p.xMask a)
                else p.zMask i⟩
  | .SWAP a b =>
    ⟨fun i => if i = a then p.xMask b else if i = b then p.xMask a else p.xMask i,
     fun i => if i = a then p.zMask b else if i = b then p.zMask a else p.zMask i⟩

/-- Forward Clifford conjugation of a Pauli operator through a circuit `c`: `U P U†`. -/
def conjCircuit {n : Nat} : Circuit n → Pauli n → Pauli n
  | [], p => p
  | g :: gs, p => conjCircuit gs (conjGate g p)

/-- Backward Heisenberg propagation through a circuit `c`: `U† P U`.
    Since every Clifford generator in `Gate n` acts as an involution on unsigned symplectic
    Pauli masks, `conjCircuitBack c p = conjCircuit c.reverse p`. -/
def conjCircuitBack {n : Nat} (c : Circuit n) (p : Pauli n) : Pauli n := conjCircuit c.reverse p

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

/-- `1` for `CX`, `CZ` and `SWAP`; `0` for the one-qubit gates. -/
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

/-- Single-qubit Pauli fault channel (`X`, `Y`, or `Z`). -/
inductive SinglePauli where
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- Exhaustive list of non-trivial single-qubit Pauli faults. -/
def allSinglePaulis : List SinglePauli := [.X, .Y, .Z]

/-- Embed a single-qubit fault on qubit `q` into `Pauli n`. -/
def singleFault {n : Nat} (q : Fin n) : SinglePauli → Pauli n
  | .X => Pauli.singleX q
  | .Y => Pauli.singleY q
  | .Z => Pauli.singleZ q

/-- Propagate a single-qubit fault `(q, pt)` inserted right AFTER the first `pos` gates
    of `sched` forward through the remaining gates `sched.drop pos`. -/
def propagateFault {n : Nat} (sched : Circuit n) (pos : Nat)
    (q : Fin n) (pt : SinglePauli) : Pauli n :=
  conjCircuit (sched.drop pos) (singleFault q pt)

/-- For a Clifford circuit, check that the pulled-back ancilla Z equals the target times ancilla Z, and that ancilla X is unchanged. The target has no support on the ancilla. All equalities ignore signs. -/
def measuresStabilizer {n : Nat} (anc : Fin n) (target : Pauli n) (sched : Circuit n) : Bool :=
  isCliffordCircuit sched &&
  !(target.isNonTrivialAt anc) &&
  (conjCircuitBack sched (Pauli.singleZ anc) == Pauli.mul target (Pauli.singleZ anc)) &&
  (conjCircuitBack sched (Pauli.singleX anc) == Pauli.singleX anc)

/-- Minimize data weight over the error itself and its products with the listed local operators. -/
def minCosetWeight {n : Nat} (localGroup : List (Pauli n)) (err : Pauli n) : Nat :=
  localGroup.foldl (fun best g => Nat.min best (Pauli.mul err g).weight) err.weight

/-- Maximum residual data weight over X, Y and Z ancilla faults at every gate boundary. Clear the ancilla and minimize over the supplied local group before maximizing. -/
def maxResidualWeight {n : Nat} (ancs : List (Fin n)) (localGroup : List (Pauli n))
    (sched : Circuit n) : Nat :=
  (List.range (sched.length + 1)).foldl (fun acc pos =>
    ancs.foldl (fun acc anc =>
      allSinglePaulis.foldl (fun acc pt =>
        Nat.max acc (minCosetWeight localGroup
          ((propagateFault sched pos anc pt).clearQubits ancs))) acc) acc) 0

/-- Standard Z-stabilizer extraction schedule: `CX d_1 anc, ..., CX d_w anc`. -/
def zExtractSched {n : Nat} (anc : Fin n) (datas : List (Fin n)) : Circuit n :=
  datas.map (fun d => Gate.CX d anc)

/-- Standard X-stabilizer extraction schedule: `H anc, CX anc d_1, ..., CX anc d_w, H anc`. -/
def xExtractSched {n : Nat} (anc : Fin n) (datas : List (Fin n)) : Circuit n :=
  [Gate.H anc] ++ datas.map (fun d => Gate.CX anc d) ++ [Gate.H anc]

namespace SurfaceCodeD5

/-! The 5 × 5 patch has a hole at site 12 and an extraction ancilla at site 25. -/
abbrev N : Nat := 26
/-- Extraction ancilla, outside the 25 data sites. -/
def anc : Fin N := ⟨25, by decide⟩
/-- Site 1 of the northwest Z gauge. -/
def z0 : Fin N := ⟨6,  by decide⟩
/-- Site 2 of the northwest Z gauge. -/
def z1 : Fin N := ⟨7,  by decide⟩
/-- Site 3 of the northwest Z gauge. -/
def z2 : Fin N := ⟨11, by decide⟩
/-- Site 1 of the southeast Z gauge. -/
def z3 : Fin N := ⟨13, by decide⟩
/-- Site 2 of the southeast Z gauge. -/
def z4 : Fin N := ⟨17, by decide⟩
/-- Site 3 of the southeast Z gauge. -/
def z5 : Fin N := ⟨18, by decide⟩
/-- Site 1 of the northeast X gauge. -/
def x0 : Fin N := ⟨7,  by decide⟩
/-- Site 2 of the northeast X gauge. -/
def x1 : Fin N := ⟨8,  by decide⟩
/-- Site 3 of the northeast X gauge. -/
def x2 : Fin N := ⟨13, by decide⟩
/-- Site 1 of the southwest X gauge. -/
def x3 : Fin N := ⟨11, by decide⟩
/-- Site 2 of the southwest X gauge. -/
def x4 : Fin N := ⟨16, by decide⟩
/-- Site 3 of the southwest X gauge. -/
def x5 : Fin N := ⟨17, by decide⟩

/-- Z gauge on the northwest triple. -/
def gZNW : Pauli N := Pauli.ofZSupport [z0, z1, z2]
/-- Z gauge on the southeast triple. -/
def gZSE : Pauli N := Pauli.ofZSupport [z3, z4, z5]
/-- Product of the two Z gauges. -/
def superStabZ : Pauli N := Pauli.ofZSupport [z0, z1, z2, z3, z4, z5]
/-- The four products, up to phase, of the two Z gauges. -/
def superZGroup : List (Pauli N) := [Pauli.id N, gZNW, gZSE, superStabZ]

/-- X gauge on the northeast triple. -/
def gXNE : Pauli N := Pauli.ofXSupport [x0, x1, x2]
/-- X gauge on the southwest triple. -/
def gXSW : Pauli N := Pauli.ofXSupport [x3, x4, x5]
/-- Product of the two X gauges. -/
def superStabX : Pauli N := Pauli.ofXSupport [x0, x1, x2, x3, x4, x5]
/-- The four products, up to phase, of the two X gauges. -/
def superXGroup : List (Pauli N) := [Pauli.id N, gXNE, gXSW, superStabX]

/-- Clockwise Z extraction. -/
def badSuperSchedule : Circuit N :=
  zExtractSched anc [z1, z3, z5, z4, z2, z0]
/-- Z extraction grouped by the two weight-three gauge supports. -/
def goodSuperSchedule : Circuit N :=
  zExtractSched anc [z0, z1, z2, z3, z4, z5]
/-- Row-major X extraction. -/
def badSuperScheduleX : Circuit N :=
  xExtractSched anc [x0, x1, x3, x2, x4, x5]
/-- X extraction grouped by the two weight-three gauge supports. -/
def goodSuperScheduleX : Circuit N := xExtractSched anc [x0, x1, x2, x3, x4, x5]

end SurfaceCodeD5

namespace Registered

/-! ## A. Fixed routes: amplitude equality up to the recorded permutation -/

/-- Moving the control along a path of distinct vertices and then applying `CX` to the target
    gives the amplitudes of `CX a c`, relabeled by the swaps performed. -/
theorem perm_oneway_cx_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (hnd : allDistinct (c :: a :: mids) = true) :
    PCircuitEquivPerm M [PGate.CX a c] (onewayCX a mids c)
      (QPerm.ofSwaps (swapPathEdges (a :: mids))) := by sorry

/-- The same when both endpoints move, along two disjoint paths. -/
theorem perm_mitm_cx_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n))
    (hL : allDistinct (a :: leftMids) = true)
    (hR : allDistinct (c :: rightMids) = true)
    (hDisj : listsDisjoint (a :: leftMids) (c :: rightMids) = true) :
    PCircuitEquivPerm M [PGate.CX a c] (mitmCX a leftMids c rightMids)
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by sorry

/-- The same for the three-gate phase gadget `CX`, `RZ`, `CX`. -/
theorem perm_mitm_zz_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n)) (θ : M.Angle)
    (hL : allDistinct (a :: leftMids) = true)
    (hR : allDistinct (c :: rightMids) = true)
    (hDisj : listsDisjoint (a :: leftMids) (c :: rightMids) = true) :
    PCircuitEquivPerm M [PGate.CX a c, PGate.RZ c θ, PGate.CX a c]
      (mitmZZ a leftMids c rightMids θ)
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by sorry

/-! ## B. Breadth-first router: search, correctness, cost and lower bounds -/

/-- A path returned by `bfsPath` runs from `src` to `dst` along listed couplers, has distinct
    vertices, and its number of steps is the graph distance. -/
theorem bfsPath_sound_and_shortest {n : Nat} (liveEdges : List (Fin n × Fin n))
    (src dst : Fin n) (p : List (Fin n))
    (h : bfsPath liveEdges src dst = some p) :
    ValidPath liveEdges p ∧
    p.head? = some src ∧
    p.getLast? = some dst ∧
    allDistinct p = true ∧
    IsGraphDist liveEdges src dst (p.length - 1) := by sorry

/-- `bfsPath` succeeds whenever some walk joins `src` to `dst`. -/
theorem bfsPath_complete {n : Nat} (liveEdges : List (Fin n × Fin n))
    (src dst : Fin n) (hconn : ∃ k, Walk liveEdges src dst k) :
    (bfsPath liveEdges src dst).isSome = true := by sorry

/-- On a connected graph the router succeeds for every layout and circuit. -/
theorem routeCircuit_complete {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (hconn : Connected liveEdges)
    (σ₀ : QPerm n) (c : PCircuit Angle n) :
    (routeCircuit liveEdges σ₀ c).isSome = true := by sorry

/-- Starting from layout `σ₀`, the routed circuit `c'` gives the amplitudes of `c` relabeled by
    the returned layout `σ'`, for every `PhaseModel` and every input state. -/
theorem routeCircuit_sound_placed (M : PhaseModel) {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ₀ : QPerm n) (c : PCircuit M.Angle n)
    {c' : PCircuit M.Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    ∀ ψ : PState M n,
      evalPCircuit M c' (permuteState σ₀ ψ) ≈ₚ permuteState σ' (evalPCircuit M c ψ) := by sorry

/-- Every two-qubit gate of the routed circuit acts on a listed coupler. -/
theorem routeCircuit_hardwareValid {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ₀ : QPerm n) (c : PCircuit Angle n)
    {c' : PCircuit Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    pHardwareValid liveEdges c' = true := by sorry

/-- On a graph of diameter at most `D ≥ 1` the routed circuit has at most `3 * D - 2` two-qubit
    gates per two-qubit gate of the input. This is a worst-case bound for a greedy router. -/
theorem routeCircuit_cost_bound {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (D : Nat) (hD : 1 ≤ D)
    (hdiam : DiameterAtMost liveEdges D)
    (σ₀ : QPerm n) (c : PCircuit Angle n)
    {c' : PCircuit Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    pTwoQubitCount c' ≤ (3 * D - 2) * pTwoQubitCount c := by sorry

/-- Let distinct logical qubits `a`, `b` sit at sites at graph distance `d`. Any list of swaps
    along listed couplers after which their sites are adjacent has at least `d - 1` entries. -/
theorem swaps_lower_bound {n : Nat} (liveEdges : List (Fin n × Fin n))
    (σ : QPerm n) (a b : Fin n) (hab : a ≠ b) (d : Nat)
    (hdist : IsGraphDist liveEdges (σ.fwd a) (σ.fwd b) d)
    (swaps : List (Fin n × Fin n)) (hvalid : SwapsHardwareValid liveEdges swaps)
    (hadj : isLiveEdge liveEdges ((QPerm.applySwaps σ swaps).fwd a)
                                 ((QPerm.applySwaps σ swaps).fwd b) = true) :
    d - 1 ≤ swaps.length := by sorry

/-- Tightness of `swaps_lower_bound` for `CX`. With `a`, `b` as there, `routeGate` on `CX a b`
    succeeds; its output is `swapEdgesCX swaps` followed by one `CX` on the relocated pair, where
    `swaps` is hardware-valid, has exactly `d - 1` entries and makes the pair adjacent. At three
    `CX` per swap the circuit has `3 * d - 2` two-qubit gates. -/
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
      pTwoQubitCount c1 = 3 * d - 2 := by sorry

/-- Light cone for Pauli masks. Let `c` be a circuit in the `Gate` syntax whose two-qubit gates
    act on listed couplers, and let `p` be supported on site `a`. If `conjCircuit c p` has support
    on site `b`, at graph distance `d` from `a`, then `c` has at least `d` two-qubit gates. An
    in-place `CX a b` takes `X` on `a` to `X` on both sites, so it meets `hreach`; a circuit that
    relocates the qubits need not. `hcliff` restricts the statement to circuits on which
    `conjGate` is Clifford conjugation (the proof does not use `hcliff`, because `conjGate`
    treats `T` as the identity on masks). -/
theorem clifford_lightcone_lower_bound {n : Nat} (liveEdges : List (Fin n × Fin n))
    (c : Circuit n) (hcliff : isCliffordCircuit c = true)
    (hc : cliffordCircuitHardwareValid liveEdges c = true)
    (a b : Fin n) (d : Nat) (hdist : IsGraphDist liveEdges a b d)
    (p : Pauli n) (hsupp : ∀ q, p.isNonTrivialAt q = true → q = a)
    (hreach : (conjCircuit c p).isNonTrivialAt b = true) :
    d ≤ twoQubitGateCount c := by sorry

open SurfaceCodeD5

/-! ## C. Same measured Pauli masks, different worst-case residual weights -/

/-- Both extraction orders measure the same check, up to sign, for the Z and for the X check. -/
theorem same_checks :
    measuresStabilizer anc superStabZ goodSuperSchedule = true ∧
    measuresStabilizer anc superStabZ badSuperSchedule = true ∧
    measuresStabilizer anc superStabX goodSuperScheduleX = true ∧
    measuresStabilizer anc superStabX badSuperScheduleX = true := by sorry

/-- Worst residual data weight after one ancilla fault: `1` for the grouped order and `2` for
    the other order, for the Z and for the X check. -/
theorem super_schedules_max_residual_weight :
    maxResidualWeight [anc] superZGroup goodSuperSchedule = 1 ∧
    maxResidualWeight [anc] superZGroup badSuperSchedule = 2 ∧
    maxResidualWeight [anc] superXGroup goodSuperScheduleX = 1 ∧
    maxResidualWeight [anc] superXGroup badSuperScheduleX = 2 := by sorry

end Registered
end QuantumJIT
