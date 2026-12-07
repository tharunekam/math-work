import CircleAngularCut

open Finset Set
open scoped BigOperators

namespace Erdos132.CirclePhase

open Erdos132.CircleCalculus Erdos132.CircleAngularCut

noncomputable section

private theorem far_set (H : Finset ℕ) (b scale offset : ℝ) (far : 3≤b)
    (positive : 0<scale) (inside : ∀ j∈H, offset+scale*(j:ℝ) ∈ Set.Ico 0 (2*Real.pi))
    (old : ∀ j∈H, -1≤argument ((1-b^2)/2) b (offset+scale*(j:ℝ))) : H.card≤1 := by
  have zero {j : ℕ} (hj : j∈H) : offset+scale*(j:ℝ)=0 := by
    let x := offset+scale*(j:ℝ)
    have base : ((1-b^2)/2)+b ≤ -1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr far) (show 0≤b+1 by linarith)]
    have lower := old j hj
    change -1≤((1-b^2)/2)+b*Real.cos x at lower
    have one : Real.cos x=1 := by
      apply le_antisymm (Real.cos_le_one _)
      by_contra! less
      have gap := mul_lt_mul_of_pos_left less (show 0<b by linarith)
      linarith
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by
      have pos := (inside j hj).1
      dsimp [x]
      linarith [Real.pi_pos]) (inside j hj).2).mp one
  apply Finset.card_le_one.mpr
  intro j hj k hk
  have a := zero hj
  have d := zero hk
  have eq : scale*(j:ℝ)=scale*(k:ℝ) := by linarith
  have eq' : (j:ℝ)=(k:ℝ) := mul_left_cancel₀ positive.ne' eq
  exact_mod_cast eq'

/-- Explicit phase adjustment. Lift each residue of Fin t into one period; adding t
changes its angle by precisely 2π and preserves its cosine. -/
theorem order_from_hits {t : ℕ} (ht : 0<t) (H : Finset (Fin t)) (b gamma : ℝ)
    (hb : 0<b) (hne : b ≠ 1) (lower : -Real.pi≤gamma) (upper : gamma≤Real.pi)
    (labels : ∀ j∈H, ∃ e : ℕ, e≤t/2 ∧ Real.cos (2*Real.pi*e/t) =
        (1-b^2)/2+b*Real.cos (2*Real.pi*(j.val:ℝ)/t-gamma))
    (dense : t/2≤H.card) : t≤51 := by
  classical
  let s := 2*Real.pi/(t:ℝ)
  have tr : 0<(t:ℝ) := by exact_mod_cast ht
  have hs : 0<s := div_pos (by positivity) tr
  have period : s*(t:ℝ)=2*Real.pi := div_mul_cancel₀ _ tr.ne'
  let raw := fun j : Fin t => s*(j.val:ℝ)-gamma
  let idx := fun j : Fin t => if raw j<0 then j.val+2*t else if raw j<2*Real.pi then j.val+t else j.val
  let off := -gamma-2*Real.pi
  have injective : Function.Injective idx := by
    intro i j ex
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    dsimp only [idx] at ex
    split_ifs at ex <;> omega
  have lift (j : Fin t) : off+s*(idx j:ℝ) ∈ Set.Ico 0 (2*Real.pi) ∧
      Real.cos (off+s*(idx j:ℝ))=Real.cos (raw j) := by
    have jlo : 0≤s*(j.val:ℝ) := by positivity
    have js : (j.val:ℝ)<(t:ℝ) := by exact_mod_cast j.isLt
    have jhi : s*(j.val:ℝ)<2*Real.pi := by rw [←period]; exact mul_lt_mul_of_pos_left js hs
    by_cases h : raw j<0
    · have eq : off+s*(idx j:ℝ)=raw j+2*Real.pi := by
        simp only [idx,if_pos h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,raw,off]
        nlinarith only [period]
      rw [eq,Real.cos_add_two_pi]
      refine ⟨⟨?_,?_⟩,rfl⟩
      · dsimp [raw]
        linarith [Real.pi_pos]
      · linarith
    · by_cases high : raw j<2*Real.pi
      · have eq : off+s*(idx j:ℝ)=raw j := by
          simp only [idx,if_neg h,if_pos high,Nat.cast_add,off,raw]
          nlinarith only [period]
        rw [eq]
        exact ⟨⟨le_of_not_gt h,high⟩,rfl⟩
      · have eq : off+s*(idx j:ℝ)=raw j-2*Real.pi := by simp [idx,h,high,off,raw] <;> ring
        rw [eq,Real.cos_sub_two_pi]
        refine ⟨⟨by linarith,?_⟩,rfl⟩
        dsimp [raw]
        linarith [Real.pi_pos]
  let G := H.image idx
  have cG : G.card=H.card := Finset.card_image_of_injective _ injective
  have inside (j : ℕ) (hj : j∈G) : off+s*(j:ℝ) ∈ Set.Ico 0 (2*Real.pi) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact (lift i).1
  have old (j : ℕ) (hj : j∈G) : ∃ e : ℕ, 2*e≤t ∧
      Real.cos (s*(e:ℝ)) = argument ((1-b^2)/2) b (off+s*(j:ℝ)) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨e,he,matchEq⟩ := labels i hi
    have scale (v : ℕ) : s*(v:ℝ)=2*Real.pi*(v:ℝ)/(t:ℝ) := by unfold s; ring
    refine ⟨e,by omega,?_⟩
    change Real.cos (s*(e:ℝ))=(1-b^2)/2+b*Real.cos (off+s*(idx i:ℝ))
    rw [(lift i).2]
    change Real.cos (s*(e:ℝ))=(1-b^2)/2+b*Real.cos (s*(i.val:ℝ)-gamma)
    simpa only [scale] using matchEq
  by_cases h3 : b<3
  · apply full_period (cap:=3*t) G b s off hb hne h3 hs period
    · intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      have less := i.isLt
      dsimp only [idx]
      split_ifs <;> omega
    · intro j hj
      exact ⟨(inside j hj).1,(inside j hj).2.le⟩
    · exact old
    · rwa [cG]
  · have few := far_set G b s off (le_of_not_gt h3) hs inside (by
      intro j hj
      obtain ⟨e,_,he⟩ := old j hj
      rw [←he]
      exact Real.neg_one_le_cos _)
    omega

#print axioms order_from_hits

end

end Erdos132.CirclePhase
