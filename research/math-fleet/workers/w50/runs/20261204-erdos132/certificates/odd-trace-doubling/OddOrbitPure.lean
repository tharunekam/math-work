import OddSignedOrbit

namespace Erdos132.OddOrbitPure

open AmbientTrace OddGridAxis PhysicalOddSpokes OddGridSpectrum OddSignedOrbit
open scoped Classical

def sqd (x y : ℂ) : ℂ := (((dist x y)^2 : ℝ):ℂ)

noncomputable def scaled (q : ℕ) (b : ℝ) : Finset ℂ :=
  bank (traces q) (2*(b:ℂ)^2) (-(b:ℂ)^2)

noncomputable def ringSites (q : ℕ) (b : ℝ) : Finset ℂ :=
  (grid q).image (fun ρ => ρ*(b:ℂ))

noncomputable def pure (q : ℕ) (b : ℝ) : Finset ℂ :=
  ((radial q b\chordBank q)\scaled q b)\{1,(b:ℂ)^2}

theorem plenty {q : ℕ} (K : Subfield ℂ) (σ : K→+*K) (valid : ∀t∈traces q,Trace K σ t)
    {b : ℝ} (bn : b≠0) (bo : b≠1) :
    (traces q).card≤(pure q b).card+6 := by
  classical
  let R := radial q b
  let O := chordBank q
  let S := scaled q b
  let E : Finset ℂ := {1,(b:ℂ)^2}
  have nz : (b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr bn
  have other : (b:ℂ)≠1 := fun eq => bo (Complex.ofReal_injective (show (b:ℂ)=((1:ℝ):ℂ) from eq))
  have size : R.card=(traces q).card := bank_size _ (neg_ne_zero.mpr nz)
  have left : (R∩O).card≤2 := by
    apply banks_overlap K σ (traces q) valid (neg_ne_zero.mpr nz) (by norm_num)
    rintro ⟨_,eq⟩
    exact other (by linear_combination -eq)
  have right : (R∩S).card≤2 := by
    apply banks_overlap K σ (traces q) valid (neg_ne_zero.mpr nz) (neg_ne_zero.mpr (pow_ne_zero _ nz))
    rintro ⟨_,eq⟩
    have fact : (b:ℂ)*((b:ℂ)-1)=0 := by linear_combination eq
    exact other (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left nz))
  have subset : (R\O)∩S⊆R∩S := by
    intro x h
    obtain ⟨l,r⟩ := Finset.mem_inter.mp h
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp l).1,r⟩
  have right' := (Finset.card_le_card subset).trans right
  have ecount : E.card≤2 := by simpa [E] using Finset.card_insert_le (1:ℂ) ({(b:ℂ)^2}:Finset ℂ)
  have endsub : ((R\O)\S)∩E⊆E := Finset.inter_subset_right
  have e' := (Finset.card_le_card endsub).trans ecount
  have a := Finset.card_sdiff_add_card_inter R O
  have c := Finset.card_sdiff_add_card_inter (R\O) S
  have d := Finset.card_sdiff_add_card_inter ((R\O)\S) E
  change (traces q).card≤((((R\O)\S)\E).card)+6
  omega

theorem grid_squared {q : ℕ} (pos : 0<q) {x y : ℂ} (hx : x∈grid q) (hy : y∈grid q) :
    sqd x y=2-trc (x/y) ∧ trc (x/y)∈traces q := by
  have px := (mem_grid pos).mp hx
  have py := (mem_grid pos).mp hy
  exact ⟨old_squared (unit_of_root pos.ne' px) (unit_of_root pos.ne' py),
    Finset.mem_image_of_mem _ ((mem_grid pos).mpr (by rw [div_pow,px,py,div_one]))⟩

theorem grid_label {q : ℕ} (pos : 0<q) {x y : ℂ} (hx : x∈grid q) (hy : y∈grid q) :
    sqd x y∈chordBank q := by
  obtain ⟨eq,t⟩ := grid_squared pos hx hy
  exact Finset.mem_image.mpr ⟨trc (x/y),t,by change 2+(-1)*trc (x/y)=sqd x y;rw [eq];ring⟩

theorem scale_sqd (x y : ℂ) (b : ℝ) : sqd (x*(b:ℂ)) (y*(b:ℂ))=(b:ℂ)^2*sqd x y := by
  unfold sqd
  simp only [dist_eq_norm,←sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem second_label {q : ℕ} (pos : 0<q) {x y : ℂ} (b : ℝ)
    (hx : x∈ringSites q b) (hy : y∈ringSites q b) : sqd x y∈scaled q b := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨eq,t⟩ := grid_squared pos hu hv
  refine Finset.mem_image.mpr ⟨trc (u/v),t,?_⟩
  change 2*(b:ℂ)^2+(-(b:ℂ)^2)*trc (u/v)=sqd (u*(b:ℂ)) (v*(b:ℂ))
  rw [scale_sqd,eq]
  ring

theorem center_first {q : ℕ} (pos : 0<q) {x : ℂ} (hx : x∈grid q) : sqd x 0=1 := by
  have ux := unit_of_root pos.ne' ((mem_grid pos).mp hx)
  simp [sqd,dist_eq_norm,ux]

theorem center_second {q : ℕ} (pos : 0<q) {x : ℂ} (b : ℝ)
    (hx : x∈ringSites q b) : sqd x 0=(b:ℂ)^2 := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  simpa [center_first pos hu] using scale_sqd u 0 b

theorem symmetric (x y : ℂ) : sqd x y=sqd y x := by simp only [sqd,dist_comm x y]

/-- Every pair at a surviving label has one endpoint on each of the two grids. -/
theorem cross_only {q : ℕ} (pos : 0<q) (b : ℝ) {A : Finset ℂ}
    (cover : A⊆insert 0 (grid q∪ringSites q b)) {d : ℂ} (pd : d∈pure q b)
    {x y : ℂ} (hx : x∈A) (hy : y∈A) (ne : x≠y) (eq : sqd x y=d) :
    (x∈ringSites q b ∧ y∈grid q) ∨ (y∈ringSites q b ∧ x∈grid q) := by
  classical
  obtain ⟨p,exc⟩ := Finset.mem_sdiff.mp pd
  obtain ⟨p,second⟩ := Finset.mem_sdiff.mp p
  obtain ⟨_,old⟩ := Finset.mem_sdiff.mp p
  have one : d≠1 := fun e => exc (Finset.mem_insert.mpr (Or.inl e))
  have bb : d≠(b:ℂ)^2 := fun e => exc (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr e))
  have noncentral {v w : ℂ} (neq : v≠w) (wA : w∈A) (hit : sqd v w=d) : v≠0 := by
    rintro rfl
    have nz : w≠0 := Ne.symm neq
    obtain a|r := Finset.mem_union.mp ((Finset.mem_insert.mp (cover wA)).resolve_left nz)
    · exact one (hit.symm.trans ((symmetric 0 w).trans (center_first pos a)))
    · exact bb (hit.symm.trans ((symmetric 0 w).trans (center_second pos b r)))
  have xn := noncentral ne hy eq
  have yn := noncentral ne.symm hx ((symmetric y x).trans eq)
  obtain xo|xr := Finset.mem_union.mp ((Finset.mem_insert.mp (cover hx)).resolve_left xn)
  · obtain yo|yr := Finset.mem_union.mp ((Finset.mem_insert.mp (cover hy)).resolve_left yn)
    · exact False.elim (old (eq ▸ grid_label pos xo yo))
    · exact Or.inr ⟨yr,xo⟩
  · obtain yo|yr := Finset.mem_union.mp ((Finset.mem_insert.mp (cover hy)).resolve_left yn)
    · exact Or.inl ⟨xr,yo⟩
    · exact False.elim (second (eq ▸ second_label pos b xr yr))

#print axioms plenty
#print axioms scale_sqd
#print axioms second_label
#print axioms cross_only

end Erdos132.OddOrbitPure
