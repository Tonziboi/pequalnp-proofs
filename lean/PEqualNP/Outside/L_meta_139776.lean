import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139776_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gates : List Gate := [
  ⟨.or, [1, 3]⟩,
  ⟨.and, [2, 6]⟩,
  ⟨.and, [1, 7]⟩,
  ⟨.not, [8]⟩
]

def C : Circuit := ⟨gates, 9⟩

theorem gateCount : C.size = 4 := by rfl

theorem fanInTwo : FanInTwo C := by
  unfold FanInTwo C gates
  simp

theorem checkAllRows :
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) =
        (4557430888798830399 : Nat).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_139776_aux

theorem PEqualNP.Outside.L_meta_139776 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (4557430888798830399 : Nat).testBit
          (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_139776_aux.C,
    PEqualNP.Outside.L_meta_139776_aux.fanInTwo,
    by rw [PEqualNP.Outside.L_meta_139776_aux.gateCount],
    PEqualNP.Outside.L_meta_139776_aux.checkAllRows⟩
