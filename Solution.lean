module

public import QuantumJIT.VerifiedRouter
public import QuantumJIT.QEC

/-! Proofs of the fourteen statements of `Challenge.lean`. Each is a call into the library. -/

public section

namespace QuantumJIT
namespace Registered

/-! ## A. Fixed routes: amplitude equality up to the recorded permutation -/

theorem perm_oneway_cx_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (hnd : allDistinct (c :: a :: mids) = true) :
    PCircuitEquivPerm M [PGate.CX a c] (onewayCX a mids c)
      (QPerm.ofSwaps (swapPathEdges (a :: mids))) := by
  apply QuantumJIT.perm_oneway_cx_route <;> assumption

theorem perm_mitm_cx_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n))
    (hL : allDistinct (a :: leftMids) = true)
    (hR : allDistinct (c :: rightMids) = true)
    (hDisj : listsDisjoint (a :: leftMids) (c :: rightMids) = true) :
    PCircuitEquivPerm M [PGate.CX a c] (mitmCX a leftMids c rightMids)
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by
  apply QuantumJIT.perm_mitm_cx_route <;> assumption

theorem perm_mitm_zz_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n)) (θ : M.Angle)
    (hL : allDistinct (a :: leftMids) = true)
    (hR : allDistinct (c :: rightMids) = true)
    (hDisj : listsDisjoint (a :: leftMids) (c :: rightMids) = true) :
    PCircuitEquivPerm M [PGate.CX a c, PGate.RZ c θ, PGate.CX a c]
      (mitmZZ a leftMids c rightMids θ)
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by
  apply QuantumJIT.perm_mitm_zz_route <;> assumption

/-! ## B. Breadth-first router: search, correctness, cost and lower bounds -/

theorem bfsPath_sound_and_shortest {n : Nat} (liveEdges : List (Fin n × Fin n))
    (src dst : Fin n) (p : List (Fin n))
    (h : bfsPath liveEdges src dst = some p) :
    ValidPath liveEdges p ∧
    p.head? = some src ∧
    p.getLast? = some dst ∧
    allDistinct p = true ∧
    IsGraphDist liveEdges src dst (p.length - 1) :=
  QuantumJIT.bfsPath_sound_and_shortest liveEdges src dst p h

theorem bfsPath_complete {n : Nat} (liveEdges : List (Fin n × Fin n))
    (src dst : Fin n) (hconn : ∃ k, Walk liveEdges src dst k) :
    (bfsPath liveEdges src dst).isSome = true :=
  QuantumJIT.bfsPath_complete liveEdges src dst hconn

theorem routeCircuit_complete {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (hconn : Connected liveEdges)
    (σ₀ : QPerm n) (c : PCircuit Angle n) :
    (routeCircuit liveEdges σ₀ c).isSome = true :=
  QuantumJIT.routeCircuit_complete liveEdges hconn σ₀ c

theorem routeCircuit_sound_placed (M : PhaseModel) {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ₀ : QPerm n) (c : PCircuit M.Angle n)
    {c' : PCircuit M.Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    ∀ ψ : PState M n,
      evalPCircuit M c' (permuteState σ₀ ψ) ≈ₚ permuteState σ' (evalPCircuit M c ψ) :=
  QuantumJIT.routeCircuit_sound_placed M liveEdges σ₀ c h

theorem routeCircuit_hardwareValid {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (σ₀ : QPerm n) (c : PCircuit Angle n)
    {c' : PCircuit Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    pHardwareValid liveEdges c' = true :=
  QuantumJIT.routeCircuit_hardwareValid liveEdges σ₀ c h

theorem routeCircuit_cost_bound {Angle : Type} {n : Nat}
    (liveEdges : List (Fin n × Fin n)) (D : Nat) (hD : 1 ≤ D)
    (hdiam : DiameterAtMost liveEdges D)
    (σ₀ : QPerm n) (c : PCircuit Angle n)
    {c' : PCircuit Angle n} {σ' : QPerm n}
    (h : routeCircuit liveEdges σ₀ c = some (c', σ')) :
    pTwoQubitCount c' ≤ (3 * D - 2) * pTwoQubitCount c :=
  QuantumJIT.routeCircuit_cost_bound liveEdges D hD hdiam σ₀ c h

theorem swaps_lower_bound {n : Nat} (liveEdges : List (Fin n × Fin n))
    (σ : QPerm n) (a b : Fin n) (hab : a ≠ b) (d : Nat)
    (hdist : IsGraphDist liveEdges (σ.fwd a) (σ.fwd b) d)
    (swaps : List (Fin n × Fin n)) (hvalid : SwapsHardwareValid liveEdges swaps)
    (hadj : isLiveEdge liveEdges ((QPerm.applySwaps σ swaps).fwd a)
                                 ((QPerm.applySwaps σ swaps).fwd b) = true) :
    d - 1 ≤ swaps.length :=
  QuantumJIT.swaps_lower_bound liveEdges σ a b hab d hdist swaps hvalid hadj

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
      pTwoQubitCount c1 = 3 * d - 2 :=
  QuantumJIT.routeGate_cx_optimal liveEdges σ a b hab d hdist

theorem clifford_lightcone_lower_bound {n : Nat} (liveEdges : List (Fin n × Fin n))
    (c : Circuit n) (hcliff : isCliffordCircuit c = true)
    (hc : cliffordCircuitHardwareValid liveEdges c = true)
    (a b : Fin n) (d : Nat) (hdist : IsGraphDist liveEdges a b d)
    (p : Pauli n) (hsupp : ∀ q, p.isNonTrivialAt q = true → q = a)
    (hreach : (conjCircuit c p).isNonTrivialAt b = true) :
    d ≤ twoQubitGateCount c :=
  QuantumJIT.clifford_lightcone_lower_bound liveEdges c hcliff hc a b d hdist p hsupp hreach

open SurfaceCodeD5

/-! ## C. Same measured Pauli masks, different worst-case residual weights -/

theorem same_checks :
    measuresStabilizer anc superStabZ goodSuperSchedule = true ∧
    measuresStabilizer anc superStabZ badSuperSchedule = true ∧
    measuresStabilizer anc superStabX goodSuperScheduleX = true ∧
    measuresStabilizer anc superStabX badSuperScheduleX = true := by
  exact ⟨goodSuperSchedule_verified.1, badSuperSchedule_measures,
    goodSuperScheduleX_verified.1, badSuperScheduleX_measures_yet_hooks.1⟩

theorem super_schedules_max_residual_weight :
    maxResidualWeight [anc] superZGroup goodSuperSchedule = 1 ∧
    maxResidualWeight [anc] superZGroup badSuperSchedule = 2 ∧
    maxResidualWeight [anc] superXGroup goodSuperScheduleX = 1 ∧
    maxResidualWeight [anc] superXGroup badSuperScheduleX = 2 := by
  exact SurfaceCodeD5.super_schedules_max_residual_weight

end Registered
end QuantumJIT
