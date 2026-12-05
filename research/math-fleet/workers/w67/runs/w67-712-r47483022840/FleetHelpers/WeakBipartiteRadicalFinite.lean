import FleetHelpers.WeakBipartiteRegistered
import FleetHelpers.WeakBipartiteRadical

noncomputable section
namespace FleetHelpers.WeakBipartiteRadicalFinite
open Finset WeakBipartiteSampling WeakBipartiteOrdinary
open WeakBipartiteRegistered (actualA actualB no_rectangle mixed)
variable {I J : Type*} [Fintype I] [Fintype J]

theorem normalized [DecidableEq I] [DecidableEq J] (H : Finset (Finset (I⊕J)))
    (hu : ∀ e∈H,e.card=3) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (sub : ∀ i j k,({i,j,k}:Finset (I⊕J))∈H → rule A B i j k=true)
    (tetra : squareFree A B) (hj : 0<Fintype.card J) (sized : Fintype.card J≤Fintype.card I) :
    6*(H.card:ℝ)≤((Real.sqrt 85-5)/8)*((Fintype.card I:ℝ)+Fintype.card J)^3 := by
  have hi : 0<Fintype.card I := hj.trans_le sized
  let a : ℝ := Fintype.card I
  let b : ℝ := Fintype.card J
  have ap : 0<a := by dsimp [a]; exact_mod_cast hi
  have bp : 0<b := by dsimp [b]; exact_mod_cast hj
  have np : 0<a+b := add_pos ap bp
  have ba : b≤a := by dsimp [a,b]; exact_mod_cast sized
  have unit : a/(a+b)+b/(a+b)=1 := by rw [← add_div,div_self np.ne']
  have h := WeakBipartiteRadical.upper (uniformLaw hi) (uniformLaw hj) A B tetra (a/(a+b)) (b/(a+b))
    (div_nonneg ap.le np.le) (div_nonneg bp.le np.le) (div_le_div_of_nonneg_right ba np.le) unit
  rw [countA,countB] at h
  change 3*(a/(a+b))*(b/(a+b)) *
    ((a/(a+b))*((totalA A:ℝ)/(a^2*b))+(b/(a+b))*((totalB B:ℝ)/(a*b^2)))≤(Real.sqrt 85-5)/8 at h
  have eq : 3*(a/(a+b))*(b/(a+b)) *
      ((a/(a+b))*((totalA A:ℝ)/(a^2*b))+(b/(a+b))*((totalB B:ℝ)/(a*b^2))) =
      (3*(totalA A:ℝ)+3*(totalB B:ℝ))/(a+b)^3 := by
    field_simp [ap.ne',bp.ne',np.ne']
    <;> ring
  rw [eq] at h
  have num := (div_le_iff₀ (pow_pos np 3)).mp h
  have counts : ((6*H.card:ℕ):ℝ)≤3*(totalA A:ℝ)+3*(totalB B:ℝ) := by exact_mod_cast count_bound H hu A B sub
  change 6*(H.card:ℝ) ≤ ((Real.sqrt 85-5)/8)*(a+b)^3
  push_cast at counts
  exact le_trans counts num

variable [DecidableEq I] [DecidableEq J]

theorem upper (H : Finset (Finset (I⊕J))) (hu : H.IsUniform 3)
    (hf : ¬H.ContainsCompleteHypergraph 3 4)
    (left : ∀ i k l : I,({Sum.inl i,Sum.inl k,Sum.inl l}:Finset (I⊕J))∉H)
    (right : ∀ i k l : J,({Sum.inr i,Sum.inr k,Sum.inr l}:Finset (I⊕J))∉H)
    (hj : 0<Fintype.card J) (sized : Fintype.card J≤Fintype.card I) :
    6*(H.card:ℝ)≤((Real.sqrt 85-5)/8)*((Fintype.card I:ℝ)+Fintype.card J)^3 := by
  apply normalized H hu (actualA H) (actualB H) _ (no_rectangle H hu hf) hj sized
  intro i j k h
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k
  all_goals first
    | exact (left _ _ _ h).elim
    | exact (right _ _ _ h).elim
    | simpa only [rule,actualA,actualB,decide_eq_true_eq,insert_comm,pair_comm] using h

theorem mixed_bound (H : Finset (Finset (I⊕J))) (hu : H.IsUniform 3)
    (hf : ¬H.ContainsCompleteHypergraph 3 4) (hj : 0<Fintype.card J)
    (sized : Fintype.card J≤Fintype.card I) :
    6*((mixed H).card:ℝ)≤((Real.sqrt 85-5)/8)*((Fintype.card I:ℝ)+Fintype.card J)^3 := by
  classical
  have sub : mixed H ⊆ H := filter_subset _ _
  apply upper _ (fun e he=>hu e (sub he)) _ _ _ hj sized
  · rintro ⟨s,hs,h⟩
    exact hf ⟨s,hs,h.trans sub⟩
  · intro i k l he
    obtain ⟨j,hj⟩ := (mem_filter.mp he).2.2
    simpa using hj
  · intro j k l he
    obtain ⟨i,hi⟩ := (mem_filter.mp he).2.1
    simpa using hi

/-- At the five-ninths ordered density, every two-colouring of a
tetrahedron-free triple family leaves a positive mass of monochromatic edges. -/
theorem monochromatic_gap (H : Finset (Finset (I⊕J))) (hu : H.IsUniform 3)
    (hf : ¬H.ContainsCompleteHypergraph 3 4) (hj : 0<Fintype.card J)
    (sized : Fintype.card J≤Fintype.card I)
    (dense : 5*(Fintype.card I+Fintype.card J)^3≤54*H.card) :
    (5/9-(Real.sqrt 85-5)/8)*((Fintype.card I:ℝ)+Fintype.card J)^3≤6*((H\mixed H).card:ℝ) := by
  classical
  have bound := mixed_bound H hu hf hj sized
  have sub : mixed H⊆H := filter_subset _ _
  have count : ((H\mixed H).card:ℝ)+(mixed H).card=H.card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  have de : 5*((Fintype.card I:ℝ)+Fintype.card J)^3≤54*(H.card:ℝ) := by exact_mod_cast dense
  linarith only [bound,count,de]

end FleetHelpers.WeakBipartiteRadicalFinite
