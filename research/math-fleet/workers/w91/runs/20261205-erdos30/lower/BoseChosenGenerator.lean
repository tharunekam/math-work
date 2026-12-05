import BoseQuarticConstruction

namespace W91.BoseChosenGenerator

open W91.BoseQuarticBridge W91.BoseQuarticConstruction

noncomputable section

/-- A specified primitive field element, including one found by an
order certificate, provides the cyclic coordinate map sending 1 to it. -/
theorem exists_phase_equiv {E : Type*} [Field E] [Fintype E] (M : ℕ) [NeZero M]
    (hcard : Fintype.card E-1=M) (x : E) (hx : x≠0) (hp : IsPrimitiveRoot x M) :
    ∃ e : ZMod M ≃+ Additive Eˣ, phase e 1=x := by
  classical
  let u := Units.mk0 x hx
  let f (i : Fin M) : Additive Eˣ := Additive.ofMul (u^(i:ℕ))
  have hu : Fintype.card (Additive Eˣ)=M := by
    let ueq : Additive Eˣ ≃ Eˣ :=
      ⟨Additive.toMul, Additive.ofMul, fun _ => rfl, fun _ => rfl⟩
    calc
      Fintype.card (Additive Eˣ)=Fintype.card Eˣ := Fintype.card_congr ueq
      _ = M := by rw [Fintype.card_units,hcard]
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    constructor
    · intro i j he
      apply Fin.ext
      apply hp.pow_inj i.isLt j.isLt
      have he' := congrArg (fun z : Additive Eˣ => ((Additive.toMul z : Eˣ) : E)) he
      change ((u^(i:ℕ) : Eˣ) : E)=((u^(j:ℕ) : Eˣ) : E) at he'
      simp only [Units.val_pow_eq_pow_val] at he'
      exact he'
    · rw [Fintype.card_fin,hu]
  have hgen (z : Additive Eˣ) : z ∈ AddSubgroup.zmultiples (Additive.ofMul u) := by
    obtain ⟨i,rfl⟩ := hbij.surjective z
    refine ⟨((i:ℕ):ℤ),?_⟩
    change u^((i:ℕ):ℤ)=u^(i:ℕ)
    simp
  have hn : Nat.card (Additive Eˣ)=M := by rw [Nat.card_eq_fintype_card,hu]
  refine ⟨zmodAddEquivOfGenerator hgen hn,?_⟩
  unfold phase
  simp only [zmodAddEquivOfGenerator_apply_one]
  rfl

/-- The construction consumes a primitive root in the quadratic field
directly, with its multiplicative order and the two polynomial tests. -/
theorem interval_of_primitive_point (F E : Type*) [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] (r : ℕ) (hr : 4≤r) (hcard : Fintype.card F=r+1)
    (hsize : Fintype.card E=(Fintype.card F)^2)
    (x : E) (hp : IsPrimitiveRoot x ((r+1)^2-1))
    (hF : (x*x^(r+1))*(x+x^(r+1))^2-(x*x^(r+1))^2-x*x^(r+1)-(x+x^(r+1))=0)
    (hG : (x+x^(r+1))^3-5*(x*x^(r+1))*(x+x^(r+1))+(x*x^(r+1))^2+x*x^(r+1)≠0) :
    r+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (r^2-4)) := by
  let M := r*(r+2)
  have hM : M=(r+1)^2-1 := (Nat.sub_eq_of_eq_add (by dsimp [M]; ring)).symm
  have hpos : 0 < M := by dsimp [M]; positivity
  let : NeZero M := ⟨hpos.ne'⟩
  rw [← hM] at hp
  have hx : x≠0 := by
    intro he
    have hh := hp.pow_eq_one
    rw [he,zero_pow hpos.ne'] at hh
    exact zero_ne_one hh
  have horder : Fintype.card E-1=M := by rw [hsize,hcard,hM]
  obtain ⟨e,he⟩ := exists_phase_equiv M horder x hx hp
  exact interval_of_nonexceptional_quartic F E hsize e r hr hcard hM x (x^(r+1)) he.symm rfl hF hG

end

end W91.BoseChosenGenerator
