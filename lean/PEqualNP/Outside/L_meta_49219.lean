import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_49219_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gates : List Gate := [
  ⟨.and, [3, 2]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.or, [3, 2]⟩,
  ⟨.and, [3, 5]⟩,
  ⟨.or, [2, 9]⟩,
  ⟨.and, [10, 4]⟩,
  ⟨.or, [0, 11]⟩,
  ⟨.or, [8, 4]⟩,
  ⟨.or, [6, 1]⟩,
  ⟨.and, [13, 7]⟩,
  ⟨.or, [11, 1]⟩,
  ⟨.and, [12, 5]⟩,
  ⟨.and, [17, 14]⟩,
  ⟨.and, [16, 15]⟩,
  ⟨.or, [19, 18]⟩
]

def C : Circuit := ⟨gates, 20⟩

theorem gateCount : C.size = 15 := by rfl

theorem fanInTwo : FanInTwo C := by
  unfold FanInTwo C gates
  simp

theorem checkAllRows :
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) =
        (4276676744 * 2 ^ 32 + 4171810944).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_49219_aux

theorem PEqualNP.Outside.L_meta_49219 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (4276676744 * 2 ^ 32 + 4171810944).testBit
          (PEqualNP.MetaComplexity.tableIndex x)) 15 := by
  exact ⟨PEqualNP.Outside.L_meta_49219_aux.C,
    PEqualNP.Outside.L_meta_49219_aux.fanInTwo,
    by rw [PEqualNP.Outside.L_meta_49219_aux.gateCount],
    PEqualNP.Outside.L_meta_49219_aux.checkAllRows⟩
