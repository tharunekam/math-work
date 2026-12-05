import Init
namespace GaussianProduct.Repair
theorem sameBase {A B : Type} (z : A) (u v : B) (h : u = v) : (z,u)=(z,v) := by
  refine congrArg (fun k : B => (z,k)) ?_
  exact h
theorem leftZero (F : Nat → Type) : F (0*1) = F 0 := rfl
theorem rightZero (F : Nat → Type) : F (1*0) = F 0 := rfl
end GaussianProduct.Repair
