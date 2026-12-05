import FleetHelpers.SmallBlockMass
import FleetHelpers.BlockOrientation

noncomputable section
namespace FleetHelpers.MultipartiteDeficit
open Finset FleetHelpers.SmallBlockMass
variable {B : Type*} [Fintype B] [DecidableEq B]

theorem separated (g : B → ℝ) (p : B) : g p+(∑ b ∈ univ.erase p,g b)=∑ b,g b := by
  simpa only [add_comm] using sum_erase_add (univ : Finset B) g (mem_univ p)

theorem split_two (g : B → ℝ) {p q : B} (dif : q≠p) :
    g p+g q+(∑ b ∈ (univ.erase p).erase q,g b)=∑ b,g b := by
  have hq : q∈(univ : Finset B).erase p := by simp [dif]
  have a := sum_erase_add (univ.erase p) g hq
  linarith only [a,separated g p]

theorem fsmall (z : ℝ) (lo : 0≤z) (hi : z≤1/3) : 0≤f z :=
  mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) (by linarith only [hi] : 0≤2/3-z)

theorem variance_gap (s : B → ℝ) (sn : ∀ i,0≤s i) (unit : ∑ b,s b = 1)
    (V D : ℝ) (vn : 0≤V) (gap : 5/9-D=3*V+∑ b,f (s b))
    (penalty : ∀ p q : B,q≠p → 1/3<s p → 1/3<s q →
      (1/3-(1-s p-s q))^3 ≤ 3*V) : (3/4)*V≤5/9-D := by
  classical
  by_cases allsmall : ∀ b,s b≤1/3
  · have sums := sum_nonneg (s:=(univ : Finset B)) (fun b _=>fsmall _ (sn b) (allsmall b))
    linarith only [vn,gap,sums]
  push Not at allsmall
  obtain ⟨p,hp⟩ := allsmall
  by_cases rest : ∀ b,b≠p → s b≤1/3
  · have small (b : B) (hb : b∈(univ : Finset B).erase p) : 0≤s b ∧ s b≤1/3 :=
      ⟨sn b,rest b (ne_of_mem_erase hb)⟩
    have tot := separated s p
    rw [unit] at tot
    have cost := separated (fun b=>f (s b)) p
    by_cases mid : s p<2/3
    · have good := one_large s (univ.erase p) (s p) hp mid small tot
      linarith only [vn,gap,good,cost]
    · have big : 0≤ f (s p) := by
        unfold f
        have ha : 1/3-s p≤0 := by linarith only [hp]
        have hb : 2/3-s p≤0 := by linarith only [le_of_not_gt mid]
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sn p) ha) hb
      have z := sum_nonneg (s:=univ.erase p) (fun b hb => fsmall _ (small b hb).1 (small b hb).2)
      linarith only [vn,gap,big,z,cost]
  push Not at rest
  obtain ⟨q,dif,hq⟩ := rest
  let T := ((univ : Finset B).erase p).erase q
  let a := ∑ b∈T,s b
  have mass : s p+s q+a=1 := (split_two s dif).trans unit
  have an : 0≤a := sum_nonneg (fun b _ => sn b)
  have al : a<1/3 := by linarith only [mass,hp,hq]
  have small (b : B) (hb : b∈T) : 0≤s b ∧ s b≤1/3 := by
    have le : s b≤a := single_le_sum (f:=s) (fun j _=>sn j) hb
    exact ⟨sn b,le.trans al.le⟩
  have compact : f a≤∑ b∈T,f (s b) := small_total s T small al
  have cost : f (s p)+f (s q)+(∑ b∈T,f (s b))=∑ b,f (s b) :=
    split_two (fun b=>f (s b)) dif
  have sub : a=1-s p-s q := by linarith only [mass]
  have var := penalty p q dif hp hq
  rw [← sub] at var
  have abc : f a+f (s p)+f (s q) = 3*(a-1/3)*(s p-1/3)*(s q-1/3) := by
    rw [sub]
    unfold f
    ring
  have pos := mul_nonneg (sub_nonneg.mpr al.le) (sq_nonneg (s p-s q))
  rw [sub] at abc var pos
  have good : (3/4)*V≤3*V + f a+f (s p)+f (s q) := by
    rw [sub]
    nlinarith only [var,pos,abc,pow_nonneg (by linarith only [hp,hq] : 0≤1/3-(1-s p-s q)) 3]
  linarith only [compact,cost,good,gap]

theorem weighted_upper (s : B → ℝ) (sn : ∀ i,0≤s i) (unit : ∑ b,s b = 1)
    (V D : ℝ) (vn : 0≤V) (gap : 5/9-D=3*V+∑ b,f (s b))
    (penalty : ∀ p q : B,q≠p → 1/3<s p → 1/3<s q →
      (1/3-(1-s p-s q))^3 ≤ 3*V) : D≤5/9  := by
  have bound := variance_gap s sn unit V D vn gap penalty
  linarith only [bound,vn]

#print axioms variance_gap
#print axioms weighted_upper
end FleetHelpers.MultipartiteDeficit
