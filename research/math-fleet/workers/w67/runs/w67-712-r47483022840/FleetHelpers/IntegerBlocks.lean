import FleetHelpers.MultipartiteDeficit
import FleetHelpers.IntegerSink

noncomputable section
namespace FleetHelpers.IntegerBlocks
open Finset FleetHelpers.SmallBlockMass FleetHelpers.MultipartiteDeficit
variable {B : Type*} [Fintype B] [DecidableEq B]

theorem aggregate (s : B → ℝ) (sn : ∀ i,0≤s i) (unit : ∑ b,s b=1) (E : ℝ) (nn : 0≤E)
    (penalty : ∀ p q : B,q≠p → 1/3<s p → 1/3<s q →
      (s p-1/3)*(s q-1/3)*(1/3-(1-s p-s q))≤E) :
    0≤3*E+∑ b,f (s b) := by
  classical
  by_cases allsmall : ∀ b,s b≤1/3
  · have sums := sum_nonneg (s:=(univ : Finset B)) (fun b _=>fsmall _ (sn b) (allsmall b))
    linarith only [nn,sums]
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
      linarith only [nn,good,cost]
    · have big : 0≤ f (s p) := by
        unfold f
        have ha : 1/3-s p≤0 := by linarith only [hp]
        have hb : 2/3-s p≤0 := by linarith only [le_of_not_gt mid]
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sn p) ha) hb
      have z := sum_nonneg (s:=univ.erase p) (fun b hb => fsmall _ (small b hb).1 (small b hb).2)
      linarith only [nn,big,z,cost]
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
  linarith only [compact,cost,abc,var]


def blockCost (q b : ℤ) : ℤ := b*(q-b)*(2*q-b)

theorem integer_sum (q : ℕ) (pos : 0<q) (b : B→ℕ) (total : ∑ j,b j=3*q)
    (E : ℤ) (en : 0≤E)
    (charge : ∀ p j : B,j≠p → q<b p → q<b j →
      ((b p:ℤ)-q)*((b j:ℤ)-q)*((b p:ℤ)+b j-2*q)≤E) :
    0 ≤ 3*E+∑ j,blockCost q (b j) := by
  let N : ℝ := 3*q
  let s := fun j=>(b j:ℝ)/N
  have positive : 0<N := by dsimp [N]; positivity
  have unit : ∑ j,s j=1 := by
    change (∑ j,(b j:ℝ)/N)=1
    rw [← sum_div]
    have h : (∑ j,(b j:ℝ))=3*q := by exact_mod_cast total
    rw [h]
    exact div_self positive.ne'
  have nn (j : B) : 0≤s j := div_nonneg (Nat.cast_nonneg _) positive.le
  have pen (p j : B) (dif : j≠p) (hp : 1/3<s p) (hj : 1/3<s j) :
      (s p-1/3)*(s j-1/3)*(1/3-(1-s p-s j))≤(E:ℝ)/N^3 := by
    have cast_gt (k : B) (h : (1:ℝ)/3<s k) : q<b k := by
      change 1/3<(b k:ℝ)/N at h
      have v := (lt_div_iff₀ positive).mp h
      dsimp [N] at v
      exact_mod_cast (by linarith only [v] : (q:ℝ)<b k)
    have hp' := cast_gt p hp
    have hj' := cast_gt j hj
    have h : ((b p:ℝ)-q)*((b j:ℝ)-q)*((b p:ℝ)+b j-2*q)≤(E:ℝ) := by
      exact_mod_cast charge p j dif hp' hj'
    apply (le_div_iff₀ (pow_pos positive 3)).mpr
    have eq : (s p-1/3)*(s j-1/3)*(1/3-(1-s p-s j))*N^3=
        ((b p:ℝ)-q)*((b j:ℝ)-q)*((b p:ℝ)+b j-2*q) := by
      dsimp [s,N]
      have nz : (q:ℝ)≠0 := by exact_mod_cast pos.ne'
      field_simp
      ring
    exact eq.trans_le h
  have low := aggregate s nn unit ((E:ℝ)/N^3) (div_nonneg (by exact_mod_cast en) (pow_nonneg positive.le 3)) pen
  have scale := mul_nonneg (pow_nonneg positive.le 3) low
  have val (j : B) : N^3*f (s j)=(blockCost q (b j):ℤ) := by
    dsimp [N,s,f,blockCost]
    push_cast
    have nz : (q:ℝ)≠0 := by exact_mod_cast pos.ne'
    field_simp
    ring
  have eq : N^3*(3*((E:ℝ)/N^3))=3*(E:ℝ) := by field_simp
  rw [mul_add,eq,mul_sum] at scale
  simp only [val] at scale
  exact_mod_cast scale

#print axioms integer_sum
end FleetHelpers.IntegerBlocks
