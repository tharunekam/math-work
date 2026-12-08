import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

namespace E138Regularity.Higher
open Finset

private theorem original_collision_in_range (S : Finset ℕ) (f : ℕ → ℕ) (m : ℕ)
    (fit : ∀ x ∈ S, f x<m) (many : m<S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x<y ∧ f x=f y := by
  classical
  by_contra none
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with h | h | h
    · exact (none ⟨x,hx,y,hy,h,eq⟩).elim
    · exact h
    · exact (none ⟨y,hy,x,hx,h,eq.symm⟩).elim
  have sub : S.image f ⊆ range m := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (fit x hx)
  have sz := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at sz
  exact (not_lt_of_ge sz) many

/-- Two original short-gap hits determine a positive t. A second
collision modulo t*K then produces two original far hits at distance
k*t with k at least K, without ordering a whole residue fiber. -/
theorem paired_original_weyl_gaps (S : Finset ℕ) (N B K : ℕ)
    (bounded : ∀ x ∈ S, x<N) (bp : 0<B) (kp : 0<K)
    (blocks : N/B+1<S.card) (residues : B*K<S.card) :
    ∃ t k x y a b : ℕ, 0<t ∧ t≤B ∧ K≤k ∧ k≤N ∧
      x ∈ S ∧ y ∈ S ∧ y=x+t ∧ a ∈ S ∧ b ∈ S ∧ b=a+k*t := by
  obtain ⟨x,hx,y,hy,xy,block⟩ := original_collision_in_range S (fun z => z/B)
    (N/B+1) (fun z hz => Nat.lt_succ_of_le (Nat.div_le_div_right (bounded z hz).le)) blocks
  let t := y-x
  have tp : 0<t := Nat.sub_pos_of_lt xy
  have close : t≤B := by
    have xc := Nat.mod_add_div x B
    have yc := Nat.mod_add_div y B
    have yr := Nat.mod_lt y bp
    rw [block] at xc
    dsimp only [t]
    omega
  let M := t*K
  have mp : 0<M := Nat.mul_pos tp kp
  have many : M<S.card := (Nat.mul_le_mul_right K close).trans_lt residues
  obtain ⟨a,ha,b,hb,ab,res⟩ := original_collision_in_range S (fun z => z%M)
    M (fun z _ => Nat.mod_lt z mp) many
  have qle : a/M≤b/M := Nat.div_le_div_right ab.le
  have qlt : a/M<b/M := by
    by_contra! back
    have agree : a/M=b/M := by omega
    have h₀ := Nat.mod_add_div a M
    rw [agree,res,Nat.mod_add_div] at h₀
    omega
  let k := K*(b/M-a/M)
  have big : K≤k := by
    have bound := Nat.mul_le_mul_left K (show 1≤b/M-a/M by omega)
    simpa only [Nat.mul_one,k] using bound
  have yx : y=x+t := by dsimp only [t]; omega
  have ba : b=a+k*t := by
    have rep : a+M*(b/M-a/M)=b := calc
      _ = (a%M+M*(a/M))+M*(b/M-a/M) := by rw [Nat.mod_add_div]
      _ = a%M+M*(a/M+(b/M-a/M)) := by rw [Nat.mul_add,Nat.add_assoc]
      _ = b := by rw [show a/M+(b/M-a/M)=b/M by omega,res,Nat.mod_add_div]
    simpa only [k,M,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using rep.symm
  have short : k≤N := by
    have h₁ := Nat.mul_le_mul_left k (show 1≤t from tp)
    have h₂ := bounded b hb
    rw [Nat.mul_one] at h₁
    omega
  exact ⟨t,k,x,y,a,b,tp,close,big,short,hx,hy,yx,ha,hb,ba⟩

end E138Regularity.Higher
