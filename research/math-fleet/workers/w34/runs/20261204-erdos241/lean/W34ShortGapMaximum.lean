import W34DifferencePrefix
import W34ExtremalRestriction

/-! # A uniform upper bound for the density of short positive differences -/

namespace W34ShortGapMaximum

open W34Signed W34Difference W34DifferencePrefix W34ExtremalRestriction

theorem occupancy_le {A : Finset ℕ} (h : IsB3 A) {a b T : ℕ} (hw : a-b≤T) :
    (A ∩ Finset.Ioo b a).card ≤ Erdos241.f T 3 := by
  apply le_trans _ (slice_card_le h (by decide : 0<1) b T)
  apply Finset.card_le_card_of_injOn (fun x : ℕ => x-b)
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxA,hxI⟩
    rcases Finset.mem_Ioo.mp hxI with ⟨hbx,hxa⟩
    apply Finset.mem_filter.mpr
    change x-b ∈ Finset.Icc 1 T ∧ 1*(x-b)+b ∈ A
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [one_mul, Nat.sub_add_cancel hbx.le] using hxA
  · intro x hx y hy heq
    rcases Finset.mem_Ioo.mp (Finset.mem_inter.mp hx).2 with ⟨hbx,_⟩
    rcases Finset.mem_Ioo.mp (Finset.mem_inter.mp hy).2 with ⟨hby,_⟩
    change x-b=y-b at heq
    omega

theorem positive_window_bound {A : Finset ℕ} (h : IsB3 A) (T : ℕ) :
    2*(positiveThrough A (T:ℤ)).card ≤ T+1+2*Erdos241.f T 3 := by
  classical
  let P := positiveThrough A (T:ℤ)
  change 2*P.card≤T+1+2*Erdos241.f T 3
  rcases P.eq_empty_or_nonempty with he | hn
  · simp [he]
  let z := P.max' hn
  have hz : z∈P := Finset.max'_mem P hn
  obtain ⟨hzd,hzi⟩ := Finset.mem_inter.mp hz
  obtain ⟨hpos,hzT⟩ := Finset.mem_Icc.mp hzi
  obtain ⟨a,ha,b,hb,hab⟩ := mem_differenceSet.mp hzd
  have hgt : b<a := by omega
  have hwidth : a-b≤T := by omega
  have hsame : P=positiveThrough A z := by
    ext x
    constructor
    · intro hx
      obtain ⟨hd,hi⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hd,Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1,Finset.le_max' P x hx⟩⟩
    · intro hx
      obtain ⟨hd,hi⟩ := Finset.mem_inter.mp hx
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_inter.mpr ⟨hd,Finset.mem_Icc.mpr ⟨h1,h2.trans hzT⟩⟩
  have hpre := positive_prefix_bound h ha hb hgt
  rw [hab,← hsame] at hpre
  have hk := occupancy_le h hwidth
  omega

end W34ShortGapMaximum
