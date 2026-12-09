import GhostOrdinaryDistinct
import GhostStatisticLimit

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostActiveUniqueness
open WastlundGhostOrdinaryDistinct WastlundGhostDeletion WastlundGhostStatistic
open WastlundGhostStatisticLimit WastlundGhostVolume WastlundExponentialBoard

variable {m n : ℕ}

def extend (S : Finset (Fin n)) (v : S → ℝ) (c : Fin n) : ℝ :=
  if h : c∈S then v ⟨c,h⟩ else 0

def linear (S : Finset (Fin n)) (s : Support m n) :
    (Board m n × (S → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := amount p.1 (extend S p.2) s
  map_add' p q := by
    unfold amount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨o,c⟩ _
    cases o with
    | none => by_cases h : c ∈ S <;> simp [extend,h]
    | some r => rfl
  map_smul' r p := by
    unfold amount
    change _ = r * ∑ e ∈ s, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨o,c⟩ _
    cases o with
    | none => by_cases h : c ∈ S <;> simp [extend,h]
    | some r => rfl

def basis (S : Finset (Fin n)) (e : Edge (Fin m) (Fin n)) : Board m n × (S → ℝ) :=
  (fun r c => if (some r,c)=e then 1 else 0, fun c => if (none,c.val)=e then 1 else 0)

theorem atBasis (S : Finset (Fin n)) (s : Support m n) (hs : enabled (S:Set (Fin n)) s)
    (e : Edge (Fin m) (Fin n)) :
    linear S s (basis S e) = (if e∈s then (1:ℝ) else 0) := by
  classical
  change (∑ f ∈ s, f.1.elim (extend S (basis S e).2 f.2) (fun r => (basis S e).1 r f.2)) = _
  calc
    _ = ∑ f ∈ s, if e=f then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      rintro ⟨o,c⟩ hc
      cases o with
      | none =>
        have h : c ∈ S := hs c hc
        simp [extend,basis,h,eq_comm]
      | some r => simp [basis,eq_comm]
    _ = _ := by simp

theorem nullTie (S : Finset (Fin n)) (s t : Support m n)
    (hs : enabled (S:Set (Fin n)) s) (ht : enabled (S:Set (Fin n)) t) (hne : s≠t) :
    ((volume : Measure (Board m n)).prod (volume : Measure (S → ℝ))) {y | linear S s y = linear S t y}=0 := by
  classical
  let L := linear S s-linear S t
  have hk : L.ker ≠ ⊤ := by
    intro htop
    have he (y) : linear S s y = linear S t y := by
      have hy : y ∈ L.ker := by rw [htop]; exact Submodule.mem_top
      exact sub_eq_zero.mp hy
    apply hne
    ext e
    have h := he (basis S e)
    rw [atBasis S s hs,atBasis S t ht] at h
    by_cases h₁ : e ∈ s <;> by_cases h₂ : e ∈ t <;> simp [h₁,h₂] at h ⊢
  have he : {y | linear S s y = linear S t y} = (L.ker : Set (Board m n × (S → ℝ))) := by
    ext y
    change _ ↔ linear S s y-linear S t y=0
    exact sub_eq_zero.symm
  rw [he]
  letI hrow : (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).IsAddHaarMeasure
    infer_instance
  letI hboard : (volume : Measure (Board m n)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin m => (volume : Measure (Fin n → ℝ)))).IsAddHaarMeasure
    infer_instance
  letI hactive : (volume : Measure (S → ℝ)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : S => (volume : Measure ℝ))).IsAddHaarMeasure
    infer_instance
  letI hprod : ((volume : Measure (Board m n)).prod (volume : Measure (S → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.addHaar_submodule ((volume : Measure (Board m n)).prod (volume : Measure (S → ℝ))) L.ker hk

theorem sectionDistinct (S : Finset (Fin n)) :
    ∀ᵐ a ∂boardLaw m n, ∀ᵐ v : S → ℝ ∂volume,
      ∀ s t : Support m n, enabled (S:Set (Fin n)) s → enabled (S:Set (Fin n)) t →
      amount a (extend S v) s = amount a (extend S v) t → s=t := by
  classical
  have hac : (boardLaw m n).prod (volume : Measure (S → ℝ)) ≪ volume :=
    (boardAC m n).prod Measure.AbsolutelyContinuous.rfl
  have all : ∀ᵐ q ∂(boardLaw m n).prod (volume : Measure (S → ℝ)),
      ∀ s t : Support m n, enabled (S:Set (Fin n)) s → enabled (S:Set (Fin n)) t →
      amount q.1 (extend S q.2) s = amount q.1 (extend S q.2) t → s=t := by
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    intro t
    by_cases hs : enabled (S:Set (Fin n)) s
    · by_cases ht : enabled (S:Set (Fin n)) t
      · by_cases he : s=t
        · exact Filter.Eventually.of_forall (fun _ _ _ _ => he)
        · have hz := hac (nullTie S s t hs ht he)
          have h : ∀ᵐ p ∂(boardLaw m n).prod (volume : Measure (S → ℝ)), linear S s p ≠ linear S t p := by
            rw [ae_iff]; simpa using hz
          exact h.mono (fun p hp _ _ eq => (hp eq).elim)
      · exact Filter.Eventually.of_forall (fun _ _ h => (ht h).elim)
    · exact Filter.Eventually.of_forall (fun _ h => (hs h).elim)
  exact Measure.ae_ae_of_ae_prod (p:=fun q => ∀ s t : Support m n,
    enabled (S:Set (Fin n)) s → enabled (S:Set (Fin n)) t →
    amount q.1 (extend S q.2) s = amount q.1 (extend S q.2) t → s=t) all

theorem cubeWinners (S : Finset (Fin n)) (B : Board m n → ℝ) :
    ∀ᵐ a ∂boardLaw m n, ∀ᵐ v ∂(volume.restrict (cube (↥S) (B a))),
      ∀ F : Set (Support m n), F.Nonempty → (∀ s∈F, enabled (S:Set (Fin n)) s) →
        ∃ s, uniqueBest F a (fill S (B a) v) s := by
  classical
  filter_upwards [sectionDistinct (m:=m) S] with a ha
  filter_upwards [ae_restrict_of_ae ha] with v hv
  intro F hF hEnabled
  let x := fill S (B a) v
  let T := Finset.univ.filter (fun s => s∈F)
  have hT : T.Nonempty := by
    obtain ⟨s,hs⟩ := hF
    exact ⟨s,by simp [T,hs]⟩
  obtain ⟨s,hs,hmin⟩ := T.exists_min_image (amount a x) hT
  have hb : best F a x s := ⟨by simpa [T] using hs,fun t ht => hmin t (by simp [T,ht])⟩
  have eq (t) (ht : t∈F) : amount a (extend S v) t=amount a x t :=
    samePrice S a _ _ (fun c hc => by change c ∈ S at hc; simp [x,extend,fill,hc]) t (hEnabled _ ht)
  refine ⟨s,hb,?_⟩
  intro t ht
  apply hv t s (hEnabled _ ht.1) (hEnabled _ hb.1)
  rw [eq t ht.1,eq s hb.1]
  exact le_antisymm (ht.2 s hb.1) (hb.2 t ht.1)

end WastlundGhostActiveUniqueness
