import FieldCoreContext
namespace Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.FieldTables

theorem radius_positive {A n x R} (ctx : ElevenCoreContext A n x R) (i : Fin 5) :
    0<R i.val := by
  by_cases hi : i.val<4
  · exact ctx.positive _ hi
  have e : i.val=4 := by have := i.isLt; omega
  rw [e]
  exact (ctx.positive 0 (by decide)).trans (ctx.top 0 (by decide))

theorem five_injective {A n x R} (ctx : ElevenCoreContext A n x R) :
    Function.Injective (fun i : Fin 5 => (R i.val)^2) := by
  intro i j same
  have e : R i.val=R j.val := (sq_eq_sq₀ (radius_positive ctx i).le (radius_positive ctx j).le).mp same
  by_cases hi : i.val<4
  · by_cases hj : j.val<4
    · have e′ : (fun t : Fin 4 => R t.val) ⟨i.val,hi⟩=(fun t : Fin 4 => R t.val) ⟨j.val,hj⟩ := e
      exact Fin.ext (congrArg Fin.val (ctx.injective e′))
    · have endJ : j.val=4 := by have := j.isLt; omega
      rw [endJ] at e
      exact False.elim ((ctx.top i.val hi).ne e)
  · have endI : i.val=4 := by have := i.isLt; omega
    by_cases hj : j.val<4
    · rw [endI] at e
      exact False.elim ((ctx.top j.val hj).ne e.symm)
    · apply Fin.ext
      have := j.isLt
      omega

end Erdos132.FieldTables.Exceptional.Leaves
#print axioms Erdos132.FieldTables.Exceptional.Leaves.radius_positive
#print axioms Erdos132.FieldTables.Exceptional.Leaves.five_injective
