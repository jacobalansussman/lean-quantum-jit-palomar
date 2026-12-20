module

public import QuantumJIT.GateCounts
public import QuantumJIT.QEC

public section

namespace QuantumJIT
namespace Registered

/-! ## Amplitude equality up to the recorded permutation -/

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

/-! ## Coupler checks and the link to an explicit edge list -/

theorem hardwareValidFast_mitmCX {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (liveEdges : List (Fin n × Fin n))
    (hsound : PackedAdj.SoundFor buckets liveEdges)
    (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n))
    (he : PackedAdj.edgesValid buckets (mitmSwapEdges a leftMids c rightMids) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a leftMids).val (pathLast c rightMids).val = true) :
    hardwareValidFast buckets (mitmCX (Angle := Angle) a leftMids c rightMids) = true ∧
    pHardwareValid liveEdges (mitmCX (Angle := Angle) a leftMids c rightMids) = true := by
  have hfast := QuantumJIT.hardwareValidFast_mitmCX (Angle := Angle) buckets a leftMids c rightMids he hc
  exact ⟨hfast, QuantumJIT.hardwareValidFast_sound buckets liveEdges hsound _ hfast⟩

theorem hardwareValidFast_mitmZZ {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (liveEdges : List (Fin n × Fin n))
    (hsound : PackedAdj.SoundFor buckets liveEdges)
    (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) (θ : Angle)
    (he : PackedAdj.edgesValid buckets (mitmSwapEdges a leftMids c rightMids) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a leftMids).val (pathLast c rightMids).val = true) :
    hardwareValidFast buckets (mitmZZ (Angle := Angle) a leftMids c rightMids θ) = true ∧
    pHardwareValid liveEdges (mitmZZ (Angle := Angle) a leftMids c rightMids θ) = true := by
  have hfast := QuantumJIT.hardwareValidFast_mitmZZ (Angle := Angle) buckets a leftMids c rightMids θ he hc
  exact ⟨hfast, QuantumJIT.hardwareValidFast_sound buckets liveEdges hsound _ hfast⟩

theorem hardwareValidFast_sound {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (liveEdges : List (Fin n × Fin n))
    (hsound : PackedAdj.SoundFor buckets liveEdges) (c : PCircuit Angle n)
    (hfast : hardwareValidFast buckets c = true) :
    pHardwareValid liveEdges c = true := by
  apply QuantumJIT.hardwareValidFast_sound <;> assumption

/-! ## Symbolic gate counts before cancellation or native decomposition -/

theorem linearBridge_length {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (hne : mids ≠ []) :
    (linearBridge a mids c).length = 4 * mids.length := by
  apply QuantumJIT.linearBridge_length <;> assumption

theorem onewayCX_length {Angle : Type} {n : Nat} (a : Fin n) (mids : List (Fin n))
    (c : Fin n) :
    (onewayCX (Angle := Angle) a mids c).length = 3 * mids.length + 1 := by
  apply QuantumJIT.onewayCX_length <;> assumption

theorem mitmCX_length {Angle : Type} {n : Nat} (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) :
    (mitmCX (Angle := Angle) a leftMids c rightMids).length =
      3 * (leftMids.length + rightMids.length) + 1 := by
  apply QuantumJIT.mitmCX_length <;> assumption

theorem mitmZZ_length {Angle : Type} {n : Nat} (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) (θ : Angle) :
    (mitmZZ a leftMids c rightMids θ).length =
      3 * (leftMids.length + rightMids.length) + 3 := by
  apply QuantumJIT.mitmZZ_length <;> assumption

open SurfaceCodeD5

/-! ## Same measured Pauli masks, different worst-case residual weights -/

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
