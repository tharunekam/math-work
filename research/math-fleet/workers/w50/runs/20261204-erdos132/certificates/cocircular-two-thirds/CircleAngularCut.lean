import CircleHalfPeriod

open Finset Set
open scoped BigOperators

namespace Erdos132.CircleAngularCut

open Erdos132.CircleCalculus Erdos132.CircleHalfPeriod

noncomputable section

theorem half_set {t : ℕ} (H : Finset ℕ) (b scale offset : ℝ) (hb : 0<b)
    (hs : 0<scale) (period : scale*(t:ℝ)=2*Real.pi)
    (inside : ∀ j∈H, offset+scale*(j:ℝ) ∈ Set.Icc 0 Real.pi)
    (old : ∀ j∈H, ∃ e : ℕ, 2*e≤t ∧ Real.cos (scale*(e:ℝ)) =
      argument ((1-b^2)/2) b (offset+scale*(j:ℝ))) :
    (b<1 → 6*H.card≤t+10) ∧ (1<b → b<3 → 6*H.card≤t+24) := by
  classical
  by_cases zero : H.card=0
  · simp [zero]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero zero
  let index := H.orderEmbOfFin hm
  have member (i : Fin (m+1)) : index i ∈ H := H.orderEmbOfFin_mem hm i
  let e := fun i : Fin (m+1) => (old (index i) (member i)).choose
  have spec (i : Fin (m+1)) := (old (index i) (member i)).choose_spec
  have h := sample_budget index e index.strictMono b scale offset hb hs period
    (fun i => inside (index i) (member i)) (fun i => (spec i).1) (fun i => (spec i).2)
  simpa only [hm, Nat.succ_eq_add_one] using h

/-- Once the cyclic indices are represented inside a single 2π period, reflect the second
half and apply the same half-period sample theorem twice. The original phase can be arbitrary. -/
theorem full_period {t cap : ℕ} (H : Finset ℕ) (b scale offset : ℝ) (hb : 0<b)
    (hne : b ≠ 1) (hthree : b<3) (hs : 0<scale) (period : scale*(t:ℝ)=2*Real.pi)
    (bounded : ∀ j∈H, j≤cap)
    (inside : ∀ j∈H, offset+scale*(j:ℝ) ∈ Set.Icc 0 (2*Real.pi))
    (old : ∀ j∈H, ∃ e : ℕ, 2*e≤t ∧ Real.cos (scale*(e:ℝ)) =
      argument ((1-b^2)/2) b (offset+scale*(j:ℝ)))
    (dense : t/2≤H.card) : t≤51 := by
  classical
  let test := fun j : ℕ => offset+scale*(j:ℝ) ≤ Real.pi
  let L := H.filter test
  let J := H.filter (fun j => ¬test j)
  let R := J.image (fun j => cap-j)
  let off := 2*Real.pi-offset-scale*(cap:ℝ)
  have split : L.card+J.card=H.card := Finset.card_filter_add_card_filter_not (s:=H) test
  have jm {j : ℕ} (hj : j∈J) := (Finset.mem_filter.mp hj).1
  have jb {j : ℕ} (hj : j∈J) : j≤cap := bounded j (jm hj)
  have card : R.card=J.card := by
    apply Finset.card_image_iff.mpr
    intro i hi j hj eq
    have a := jb hi
    have z := jb hj
    change cap-i=cap-j at eq
    omega
  have flip (j : ℕ) (hj : j∈J) : off+scale*((cap-j:ℕ):ℝ)=2*Real.pi-(offset+scale*(j:ℝ)) := by
    rw [Nat.cast_sub (jb hj)]
    unfold off
    ring
  have left := half_set L b scale offset hb hs period (by
    intro j hj
    obtain ⟨hJ,hx⟩ := Finset.mem_filter.mp hj
    exact ⟨(inside j hJ).1,hx⟩) (fun j hj => old j (Finset.mem_filter.mp hj).1)
  have right := half_set R b scale off hb hs period (by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    rw [flip j hj]
    have hhi := (inside j (jm hj)).2
    have hlo := (Finset.mem_filter.mp hj).2
    change ¬offset+scale*(j:ℝ) ≤ Real.pi at hlo
    constructor <;> linarith) (by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨e,hcap,he⟩ := old j (jm hj)
    refine ⟨e,hcap,?_⟩
    rw [flip j hj]
    simpa only [argument,Real.cos_two_pi_sub] using he)
  rcases lt_or_gt_of_ne hne with inner | outer
  · have hh := left.1 inner
    have hr := right.1 inner
    omega
  · have hh := left.2 outer hthree
    have hr := right.2 outer hthree
    omega

#print axioms half_set
#print axioms full_period

end

end Erdos132.CircleAngularCut
