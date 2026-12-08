module
public import RawTwoExteriorClassification
public import RegularLeaveOrder
@[expose] public section
namespace Erdos552.RawSquareHost

/-- Both permitted models are irregular, so a regular C4-free host contains
no such nonempty collection of odd-degree leave squares. -/
theorem regular_two_exterior_impossible {p s k : Nat} (T : TwoExterior p s) (hp : 0<p)
    (regular : ∀ v, degree T.graph v=k) : False := by
  let i : Fin p := ⟨0,hp⟩
  obtain ⟨deg,one,models⟩ := raw_two_exterior_classification T hp
  let core (a : Fin 4) := Fin.castAdd s (T.label i a)
  have inj : HostCubic.Injective core := fun {_ _} e =>
    T.injective i (Fin.ext (congrArg (fun z : Fin (4*p+s) => z.val) e))
  let square : Square T.graph := ⟨core,inj,T.whole i⟩
  have order := regular_square_order T.graph regular square
  have atcore := deg i 0
  rw [regular] at atcore
  subst k
  rcases models with ⟨h,_⟩|⟨h,_⟩ <;> omega

#print axioms regular_two_exterior_impossible
end Erdos552.RawSquareHost
