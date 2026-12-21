module

/-!
# Supporting checks for fixed routes: a packed coupling table and gate counts

The seven statements in `Registered` are the comparison targets of the configuration
`comparator.supporting.json`. They accompany the fixed-route statements of `Challenge.lean`.

**Coupler checks (three statements).** A packed table stores up to four neighbors per qubit.
If every edge the table reports is in an explicit undirected edge list (`PackedAdj.SoundFor`),
a circuit that passes the packed check passes the edge-list check. Two statements apply this
to the two-path routes, given that the table lists each swap edge in both directions and the
final pair. Soundness of the table is a hypothesis; no statement constructs a table.

**Gate counts (four statements).** Lengths of the gate lists that the route constructors emit,
before any cancellation or native decomposition. They follow directly from the definitions.

All definitions here are the same as in `Challenge.lean` and in the proof library. No statement
uses `notIn`; it is declared first because `linearBridge` and `pathLast` reuse the
pattern-matching helper that Lean generates for it, as they do in the library.
-/

@[expose] public section

namespace QuantumJIT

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

/-- Build a CNOT ladder from the intermediate vertices in reverse order. -/
def vLadderRev {n : Nat} (a : Fin n) : List (Fin n) → Fin n → Circuit n
  | [], c => [Gate.CX a c]
  | b :: rest, c => [Gate.CX b c] ++ vLadderRev a rest b ++ [Gate.CX b c]

/-- CNOT bridge along a path with intermediate sites, restoring the initial layout. -/
def linearBridge {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n) : Circuit n :=
  match mids.reverse with
  | [] => [Gate.CX a c]
  | b :: rest => vLadderRev a (b :: rest) c ++ vLadderRev a rest b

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

/-- Eight 32-bit adjacency entries per natural number, four neighbor bytes per entry. Soundness with respect to the edge list is an explicit hypothesis. -/
abbrev PackedAdj := List Nat

namespace PackedAdj

/-- Fetch the `i`-th 8-qubit bucket from a `PackedAdj` table, returning `none` if out of range. -/
def bucketGet? : PackedAdj → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => match i with | 0 => some x | k + 1 => bucketGet? xs k

/-- Search the four neighbor bytes for a directed edge. Missing buckets return `false`,
    and byte `0xff` (`255`) is reserved as an unused neighbor sentinel distinct from qubit `0`. -/
def hasEdge (buckets : PackedAdj) (u v : Nat) : Bool :=
  match bucketGet? buckets (Nat.div u 8) with
  | none => false
  | some blk =>
    if Nat.blt v 255 then
      let off := Nat.mod u 8
      let entry := Nat.mod (Nat.div blk (Nat.pow 2 (Nat.mul 32 off))) 4294967296
      let n0 := Nat.mod entry 256
      let n1 := Nat.mod (Nat.div entry 256) 256
      let n2 := Nat.mod (Nat.div entry 65536) 256
      let n3 := Nat.div entry 16777216
      Nat.beq n0 v || Nat.beq n1 v || Nat.beq n2 v || Nat.beq n3 v
    else false

/-- Soundness invariant: every coupler `(u, v)` reported live by `buckets` belongs to `liveEdges`. -/
def SoundFor {n : Nat} (buckets : PackedAdj) (liveEdges : List (Fin n × Fin n)) : Prop :=
  ∀ (u v : Fin n), hasEdge buckets u.val v.val = true →
    liveEdges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) = true

/-- Test a two-qubit gate using its ordered pair of indices. -/
def gateValid {Angle : Type} {n : Nat} (buckets : PackedAdj) : PGate Angle n → Bool
  | .CX c tq  => hasEdge buckets c.val tq.val
  | .CZ a b   => hasEdge buckets a.val b.val
  | .SWAP a b => hasEdge buckets a.val b.val
  | _         => true

end PackedAdj

/-- Check every gate against the packed table. -/
def hardwareValidFast {Angle : Type} {n : Nat} (buckets : PackedAdj) : PCircuit Angle n → Bool
  | [] => true
  | g :: gs => if PackedAdj.gateValid buckets g then hardwareValidFast buckets gs else false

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

/-- Decidable check that every edge `(a, b)` in `edges` is live in `buckets` (both directions). -/
def PackedAdj.edgesValid {n : Nat} (buckets : PackedAdj) : List (Fin n × Fin n) → Bool
  | [] => true
  | (a, b) :: rest =>
      PackedAdj.hasEdge buckets a.val b.val &&
      PackedAdj.hasEdge buckets b.val a.val &&
      edgesValid buckets rest

namespace Registered

/-! ## Coupler checks and the link to an explicit edge list -/

/-- If the table is sound for `liveEdges`, lists every swap edge in both directions and lists
    the final pair, the two-path `CX` route passes the packed check and the edge-list check. -/
theorem hardwareValidFast_mitmCX {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (liveEdges : List (Fin n × Fin n))
    (hsound : PackedAdj.SoundFor buckets liveEdges)
    (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n))
    (he : PackedAdj.edgesValid buckets (mitmSwapEdges a leftMids c rightMids) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a leftMids).val (pathLast c rightMids).val = true) :
    hardwareValidFast buckets (mitmCX (Angle := Angle) a leftMids c rightMids) = true ∧
    pHardwareValid liveEdges (mitmCX (Angle := Angle) a leftMids c rightMids) = true := by sorry

/-- The same for the two-path phase gadget. -/
theorem hardwareValidFast_mitmZZ {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (liveEdges : List (Fin n × Fin n))
    (hsound : PackedAdj.SoundFor buckets liveEdges)
    (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) (θ : Angle)
    (he : PackedAdj.edgesValid buckets (mitmSwapEdges a leftMids c rightMids) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a leftMids).val (pathLast c rightMids).val = true) :
    hardwareValidFast buckets (mitmZZ (Angle := Angle) a leftMids c rightMids θ) = true ∧
    pHardwareValid liveEdges (mitmZZ (Angle := Angle) a leftMids c rightMids θ) = true := by sorry

/-- For a sound table, a circuit that passes the packed check passes the edge-list check. -/
theorem hardwareValidFast_sound {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (liveEdges : List (Fin n × Fin n))
    (hsound : PackedAdj.SoundFor buckets liveEdges) (c : PCircuit Angle n)
    (hfast : hardwareValidFast buckets c = true) :
    pHardwareValid liveEdges c = true := by sorry

/-! ## Symbolic gate counts before cancellation or native decomposition -/

/-- The layout-preserving bridge over `k = mids.length + 1` edges has `4 * k - 4` gates. -/
theorem linearBridge_length {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (hne : mids ≠ []) :
    (linearBridge a mids c).length = 4 * mids.length := by sorry

/-- The one-path route over `k = mids.length + 1` edges has `3 * k - 2` gates. -/
theorem onewayCX_length {Angle : Type} {n : Nat} (a : Fin n) (mids : List (Fin n))
    (c : Fin n) :
    (onewayCX (Angle := Angle) a mids c).length = 3 * mids.length + 1 := by sorry

/-- The two-path `CX` route has `3 * k - 2` gates, where
    `k = leftMids.length + rightMids.length + 1` counts the swap edges and the final coupler. -/
theorem mitmCX_length {Angle : Type} {n : Nat} (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) :
    (mitmCX (Angle := Angle) a leftMids c rightMids).length =
      3 * (leftMids.length + rightMids.length) + 1 := by sorry

/-- The two-path phase gadget has `3 * k` gates for the same `k`, one of them an `RZ`. -/
theorem mitmZZ_length {Angle : Type} {n : Nat} (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) (θ : Angle) :
    (mitmZZ a leftMids c rightMids θ).length =
      3 * (leftMids.length + rightMids.length) + 3 := by sorry

end Registered
end QuantumJIT
