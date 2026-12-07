import AmbientTrace

namespace Erdos132.PhysicalOddSpokes

open AmbientTrace TraceDoubling
open scoped Classical

noncomputable def matching (G : Finset ℂ) (z : ℂ) : Finset ℂ :=
  G.filter (fun x => dist z x∈G.offDiag.image (fun e => dist e.1 e.2))

def trc (x : ℂ) : ℂ := x+x⁻¹

theorem unit_of_root {q : ℕ} (hq : q≠0) {x : ℂ} (hx : x^q=1) : ‖x‖=1 := by
  apply (pow_left_inj₀ (norm_nonneg x) zero_le_one hq).mp
  rw [←norm_pow,hx,norm_one,one_pow]

theorem nonzero_of_unit {x : ℂ} (hx : ‖x‖=1) : x≠0 := by
  rintro rfl
  simpa using hx

theorem conj_unit {x : ℂ} (hx : ‖x‖=1) : (starRingEnd ℂ) x=x⁻¹ := by
  have p : x*((starRingEnd ℂ) x)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hx]
    norm_num
  calc
    _ = x⁻¹*(x*((starRingEnd ℂ) x)) := by rw [←mul_assoc,inv_mul_cancel₀ (nonzero_of_unit hx),one_mul]
    _ = _ := by rw [p,mul_one]

theorem squared (z x : ℂ) (hx : ‖x‖=1) :
    (((dist z x)^2 : ℝ) : ℂ)=z*((starRingEnd ℂ) z)+1-((starRingEnd ℂ) z*x+z/x) := by
  rw [dist_eq_norm,Complex.sq_norm,←Complex.mul_conj,map_sub,conj_unit hx]
  field_simp [nonzero_of_unit hx] <;> ring

theorem old_squared {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (((dist u v)^2 : ℝ) : ℂ)=2-trc (u/v) := by
  rw [squared u v hv,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,conj_unit hu]
  dsimp [trc]
  field_simp [nonzero_of_unit hv,nonzero_of_unit hu] <;> ring

theorem trace_doubled {q : ℕ} (K : Subfield ℂ) (σ : K→+*K)
    (rule : ∀t : K,t^q=1 → σ t=t^2) {t : ℂ} (kt : t∈K) (unit : t^q=1) (alive : t≠0) :
    Trace K σ (trc t) := by
  let T : K := ⟨t,kt⟩
  have power : T^q=1 := Subtype.ext unit
  have ne : T≠0 := fun eq => alive (congrArg Subtype.val eq)
  refine ⟨K.add_mem kt (K.inv_mem kt),?_⟩
  change σ (T+T⁻¹)=(T+T⁻¹)^2-2
  rw [map_add,map_inv₀,rule T power]
  field_simp [ne] <;> ring

/-- Actual Euclidean distances on the complex plane. The field action
is supplied by the cyclotomic power automorphism for odd regular roots. -/
theorem four (G : Finset ℂ) {q : ℕ} (hq : q≠0) (K : Subfield ℂ) (σ : K→+*K)
    (grid : ∀t∈G,t∈K ∧ t^q=1) (rule : ∀t : K,t^q=1 → σ t=t^2)
    {z : ℂ} (noncenter : z≠0) (nonunit : ‖z‖≠1) : (matching G z).card≤4 := by
  have aNZ : 1-z*((starRingEnd ℂ) z)≠0 := by
    intro eq
    have one : z*((starRingEnd ℂ) z)=1 := (sub_eq_zero.mp eq).symm
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at one
    have normSquare : ‖z‖^2=1 := by exact_mod_cast one
    exact nonunit (by nlinarith [norm_nonneg z])
  have bNZ : (starRingEnd ℂ) z≠0 := by
    intro bad
    exact noncenter ((starRingEnd ℂ).injective (bad.trans (map_zero _).symm))
  apply arbitrary_spokes K σ (matching G z) (a:=1-z*((starRingEnd ℂ) z))
    (b:=(starRingEnd ℂ) z) (c:=z) aNZ bNZ
  intro x hx
  obtain ⟨xG,old⟩ := Finset.mem_filter.mp hx
  obtain ⟨kx,xpow⟩ := grid x xG
  have ux := unit_of_root hq xpow
  refine ⟨nonzero_of_unit ux,⟨kx,rule ⟨x,kx⟩ (Subtype.ext xpow)⟩,?_⟩
  obtain ⟨⟨u,v⟩,off,eq⟩ := Finset.mem_image.mp old
  obtain ⟨uG,vG,_⟩ := Finset.mem_offDiag.mp off
  obtain ⟨ku,upow⟩ := grid u uG
  obtain ⟨kv,vpow⟩ := grid v vG
  have uu := unit_of_root hq upow
  have uv := unit_of_root hq vpow
  have distance := congrArg (fun d : ℝ => ((d^2 : ℝ) : ℂ)) eq
  change (((dist u v)^2 : ℝ) : ℂ)=(((dist z x)^2 : ℝ) : ℂ) at distance
  rw [old_squared uu uv,squared z x ux] at distance
  have rel : spoke (1-z*((starRingEnd ℂ) z)) ((starRingEnd ℂ) z) z x=trc (u/v) := by
    dsimp only [spoke]
    linear_combination distance
  rw [rel]
  apply trace_doubled K σ rule (K.div_mem ku kv)
  · rw [div_pow,upow,vpow,div_one]
  · exact div_ne_zero (nonzero_of_unit uu) (nonzero_of_unit uv)

#print axioms squared
#print axioms old_squared
#print axioms trace_doubled
#print axioms four

end Erdos132.PhysicalOddSpokes
