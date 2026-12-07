import NormalizedWindowU4
import Mathlib.NumberTheory.Bertrand

namespace E138Regularity.Higher
open Finset
open scoped BigOperators ComplexConjugate
open Classical

noncomputable def newPrimeEndpoints (p L : ℕ) [NeZero p] : Finset (ZMod p) :=
  (range (2*L)).image (fun a : ℕ => (a:ZMod p))

private theorem short_cast_injective {p M : ℕ} [NeZero p] (fits : M≤p)
    {a b : ℕ} (ha : a<M) (hb : b<M) (eq : (a:ZMod p)=(b:ZMod p)) : a=b := by
  have h := congrArg ZMod.val eq
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (ha.trans_le fits),Nat.mod_eq_of_lt (hb.trans_le fits)] using h

theorem new_prime_endpoints_card {p L : ℕ} [NeZero p] (size : 2*L≤p) :
    (newPrimeEndpoints p L).card=2*L := by
  unfold newPrimeEndpoints
  rw [card_image_of_injOn]
  · simp
  · intro a ha b hb eq
    exact short_cast_injective size (mem_range.mp ha) (mem_range.mp hb) eq

noncomputable def localCyclicSignal {p n : ℕ} [NeZero p] [NeZero n]
    (L : ℕ) (f : ZMod p → ℂ) (t q : ZMod p) (x : ZMod n) : ℂ :=
  if x.val<8*L then f (t+q*(x.val:ZMod p)) else 0

theorem local_signal_bounded {p n : ℕ} [NeZero p] [NeZero n]
    (L : ℕ) (f : ZMod p → ℂ) (bound : ∀ x, ‖f x‖≤1) (t q : ZMod p) (x : ZMod n) :
    ‖localCyclicSignal L f t q x‖≤1 := by
  unfold localCyclicSignal
  split
  · exact bound _
  · simp

/-- Passing to the short prime produces the same physical value at
every choice of endpoints, including all edge and boundary directions. -/
theorem new_prime_physical_value {p n L : ℕ} [NeZero n] [NeZero p]
    (long : 8*L≤n) (f : ZMod p → ℂ) (t q : ZMod p) (j : Fin 4 → Fin (2*L)) :
    localCyclicSignal L f t q (∑ i:Fin 4,((j i).val:ZMod n))=
      f (t+q*((∑ i:Fin 4,(j i).val:ℕ):ZMod p)) := by
  have pos : 0<L := by have := (j 0).isLt; omega
  have bound : (∑ i:Fin 4,(j i).val)<8*L := by
    have h := sum_le_sum (s:=univ) (fun i _ => (show (j i).val≤2*L-1 by have := (j i).isLt; omega))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    omega
  rw [← Nat.cast_sum]
  simp only [localCyclicSignal,ZMod.val_natCast,Nat.mod_eq_of_lt (bound.trans_le long),if_pos bound]

/-- The reserve for a local trilinear frequency box is explicit. When
its selected diagonal has window energy β/64, the new ordinary cyclic
U4 energy is at least β^16/2^495. -/
theorem new_prime_u4_reserve {n L : ℕ} [Fact n.Prime]
    (hL : 0<L) (lo : 8*L≤n) (hi : n≤16*L)
    (f : ZMod n → ℂ) (bounded : ∀ x, ‖f x‖≤1) {β : ℝ} (pos : 0<β)
    (signal : β/64 ≤ ‖𝔼 e : (Fin 4 → newPrimeEndpoints n L)×(Fin 4 → newPrimeEndpoints n L),
      boxVertexProduct (fun (_ : Fin 4 → Bool) z => f (∑ i,z i))
        (fun i => (e.1 i).val) (fun i => (e.2 i).val)‖) :
    β^16/(2:ℝ)^495 ≤
      ‖𝔼 x:ZMod n, 𝔼 h:Fin 4 → ZMod n, physicalCubeProduct (fun _ : Fin 4 → Bool => f) x h‖ := by
  classical
  let S := newPrimeEndpoints n L
  have card : S.card=2*L := new_prime_endpoints_card (by omega)
  have present : S.Nonempty := card_pos.mp (by rw [card];omega)
  have gain := normalized_window_forces_u4 S present f bounded (by positivity : 0<β/64) signal
  simp only [card,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at gain
  have npos : 0<(n:ℝ) := by exact_mod_cast (Fact.out : n.Prime).pos
  have upper : (n:ℝ)≤16*(L:ℝ) := by exact_mod_cast hi
  have rho : (1:ℝ)/8≤2*L/(n:ℝ) := (le_div_iff₀ npos).mpr (by linarith only [upper])
  have power := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) rho 8
  have reserve := (pow_le_pow_left₀ (by positivity : (0:ℝ)≤(1/8:ℝ)^8*(β/64))
    (mul_le_mul_of_nonneg_right power (by positivity : (0:ℝ)≤β/64)) 16).trans gain
  calc
    β^16/(2:ℝ)^495 = ((1/8:ℝ)^8*(β/64))^16/32768 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num)).mpr (by linarith only [reserve])

theorem exists_quartic_local_prime (L : ℕ) (pos : 0<L) :
    ∃ n : ℕ, n.Prime ∧ 8*L<n ∧ n≤16*L := by
  obtain ⟨n,prime,lower,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (8*L) (by omega)
  exact ⟨n,prime,lower,by omega⟩

end E138Regularity.Higher
