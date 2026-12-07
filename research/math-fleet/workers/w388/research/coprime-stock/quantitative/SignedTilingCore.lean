import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Counts after sieving consecutive sites by signed prime rows. All finite
identities hold on translates, including windows with zero survivors. -/
namespace W388SignedTiling

noncomputable def sites (P : Finset ℕ) (a : ℕ → ℕ) (t H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc t (t+H)).filter fun z => ∀ p ∈ P, z%p ≠ a p%p

noncomputable def first (P : Finset ℕ) (a : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun i => ∀ p ∈ P, i%p ≠ a p%p

def shifted (a : ℕ → ℕ) (t p : ℕ) := a p + t*(p-1)

theorem row_shift {p : ℕ} (hp : 0 < p) (t i a : ℕ) :
    Nat.ModEq p (t+i) a ↔ Nat.ModEq p i (a+t*(p-1)) := by
  have pred : p-1+1=p := by omega
  have mul : t+t*(p-1)=t*p := by
    calc
      t+t*(p-1)=t*(p-1)+t := Nat.add_comm _ _
      _ = t*((p-1)+1) := (Nat.mul_succ _ _).symm
      _ = t*p := by rw [pred]
  have congr : Nat.ModEq p (t+(a+t*(p-1))) a := by
    have eqn : t+(a+t*(p-1))=a+t*p := by rw [← mul]; omega
    rw [eqn]
    exact Nat.add_mul_modulus_modEq_iff.mpr Nat.ModEq.rfl
  exact ⟨fun h => Nat.ModEq.add_left_cancel' t (h.trans congr.symm),
    fun h => (h.add_left t).trans congr⟩

theorem shift_image (P : Finset ℕ) (pos : ∀ p ∈ P, 0 < p) (a : ℕ → ℕ) (t N : ℕ) :
    (first P (shifted a t) N).image (fun i => t+i) = sites P a t N := by
  classical
  ext z
  simp only [first, sites, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨⟨lo,hi⟩,avoid⟩, rfl⟩
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro p hp bad
    exact avoid p hp ((row_shift (pos p hp) t i (a p)).mp bad)
  · rintro ⟨⟨lo,hi⟩,avoid⟩
    have back : t+(z-t)=z := by omega
    refine ⟨z-t, ⟨⟨by omega,by omega⟩,?_⟩,back⟩
    intro p hp bad
    apply avoid p hp
    simpa only [back] using (row_shift (pos p hp) t (z-t) (a p)).mpr bad

theorem translate_card (P : Finset ℕ) (pos : ∀ p ∈ P, 0 < p) (a : ℕ → ℕ) (t N : ℕ) :
    (sites P a t N).card = (first P (shifted a t) N).card := by
  rw [← shift_image P pos]
  exact Finset.card_image_of_injective _ (fun u v h => Nat.add_left_cancel h)

theorem add_card (P : Finset ℕ) (a : ℕ → ℕ) (t h k : ℕ) :
    (sites P a t (h+k)).card = (sites P a t h).card + (sites P a (t+h) k).card := by
  classical
  have parts : sites P a t h ∪ sites P a (t+h) k = sites P a t (h+k) := by
    ext z
    simp only [sites, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨lo,hi⟩,avoid⟩ | ⟨⟨lo,hi⟩,avoid⟩) <;> exact ⟨⟨by omega,by omega⟩,avoid⟩
    · rintro ⟨⟨lo,hi⟩,avoid⟩
      by_cases left : z≤t+h
      · exact Or.inl ⟨⟨lo,left⟩,avoid⟩
      · exact Or.inr ⟨⟨by omega,by omega⟩,avoid⟩
  have separate : Disjoint (sites P a t h) (sites P a (t+h) k) := by
    apply Finset.disjoint_left.mpr
    intro z hl hr
    simp only [sites, Finset.mem_filter, Finset.mem_Ioc] at hl hr
    exact (Nat.not_lt_of_ge hl.1.2) hr.1.1
  rw [← parts,Finset.card_union_of_disjoint separate]

theorem stock_blocks (P : Finset ℕ) (a : ℕ → ℕ) (N : ℕ) (B : ℝ)
    (bound : ∀ t, B ≤ ((sites P a t N).card : ℝ)) (m t : ℕ) :
    (m:ℝ)*B ≤ ((sites P a t (m*N)).card : ℝ) := by
  induction m with
  | zero => simp [sites]
  | succ m ih =>
    rw [Nat.succ_mul,add_card,Nat.cast_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (bound (t+m*N))

theorem stock_window (P : Finset ℕ) (a : ℕ → ℕ) (N H t : ℕ) (B : ℝ)
    (bound : ∀ u, B ≤ ((sites P a u N).card : ℝ)) :
    ((H/N:ℕ):ℝ)*B ≤ ((sites P a t H).card : ℝ) := by
  have included : sites P a t ((H/N)*N) ⊆ sites P a t H := by
    intro z hz
    simp only [sites,Finset.mem_filter,Finset.mem_Ioc] at hz ⊢
    exact ⟨⟨hz.1.1,Nat.le_trans hz.1.2 (Nat.add_le_add_left (Nat.div_mul_le_self H N) t)⟩,hz.2⟩
  exact (stock_blocks P a N B bound (H/N) t).trans
    (by exact_mod_cast Finset.card_le_card included)

theorem half_blocks {N H : ℕ} (positive : 0<N) (one : N≤H) :
    (H:ℝ)/(2*(N:ℝ)) ≤ ((H/N:ℕ):ℝ) := by
  have q : 1≤H/N := Nat.div_pos one positive
  have base : N≤(H/N)*N := by simpa using Nat.mul_le_mul_right N q
  have rem := Nat.mod_lt H positive
  have eqn : H%N+(H/N)*N=H := by simpa [Nat.mul_comm] using Nat.mod_add_div H N
  have twice : H≤ (H/N)*N+(H/N)*N := by omega
  have cast : (H:ℝ)≤ ((H/N:ℕ):ℝ)*(N:ℝ)+((H/N:ℕ):ℝ)*(N:ℝ) := by exact_mod_cast twice
  apply (div_le_iff₀ (by positivity : 0 < 2*(N:ℝ))).mpr
  linarith

def units (n t H : ℕ) : Finset ℕ :=
  (Finset.Ioc t (t+H)).filter fun z => Nat.Coprime z n

theorem zero_rows {n : ℕ} (hn : n ≠ 0) (t H : ℕ) :
    sites n.primeFactors (fun _ => 0) t H = units n t H := by
  classical
  ext z
  simp only [sites, units, Finset.mem_filter, Nat.zero_mod]
  apply and_congr_right
  intro _
  constructor
  · intro avoid
    by_contra bad
    obtain ⟨p, prime, dz, dn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact avoid p (prime.mem_primeFactors dn hn) (Nat.mod_eq_zero_of_dvd dz)
  · intro cop p hp bad
    obtain ⟨prime,dn,_⟩ := Nat.mem_primeFactors.mp hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,prime,Nat.dvd_of_mod_eq_zero bad,dn⟩) cop

#print axioms zero_rows
#print axioms row_shift
#print axioms shift_image
#print axioms translate_card
#print axioms add_card
#print axioms stock_blocks
#print axioms stock_window
#print axioms half_blocks
end W388SignedTiling
