import OctaveVolume
import OneWidthDeletion
import CoordinatesBounds

namespace DenseSidon.MixedRadix.OctaveVolume

theorem geometry : OneWidth.Geometry volume := by
  constructor
  · intro k
    have h := (volume_bounds k).1
    rw [show k*(k+1)=k*k+k by ring] at h
    omega
  · intro k
    have h := (volume_bounds k).2
    rw [show k*(k+3)=k*k+3*k by ring] at h
    have small : k≤k*k := by
      cases k with
      | zero => decide
      | succ k =>
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+1) (show 1≤k+1 by omega)
    omega

theorem prime_product (k : ℕ) : (moduli modulus 0 k).prod = mass k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [moduli,List.prod_cons,Nat.zero_add,ih,mass]
    exact Nat.mul_comm _ _

theorem square_separation {k s : ℕ} (hk : 257 ≤ k) (hs : 256 ≤ s)
    (overlap : volume s ≤ OneWidth.labels volume k + OneWidth.labels volume s) :
    1 + (OneWidth.labels volume k + OneWidth.labels volume s) <
      2*OneWidth.labels volume (k-1) := by
  have step := (volume_step (k-1)).2
  rw [show k-1+1=k by omega] at step
  exact OneWidth.owner_separation geometry hk hs (by omega) overlap

theorem active_label_below_product {p k : ℕ} (hk : 256 ≤ k)
    (label : p ≤ 2^(OneWidth.labels volume k)) : p < (moduli modulus 0 k).prod := by
  have h := OneWidth.twice_labels_le geometry hk
  have v := (volume_bounds k).1
  have prodpos : 0<k*(k+1) := Nat.mul_pos (by omega) (by omega)
  have strict : OneWidth.labels volume k < volume k := by omega
  have positive : 0 < mass k := by
    by_contra! nh
    have ex : mass k = 0 := by omega
    have vz : volume k = 0 := by simp [volume,ex]
    omega
  rw [prime_product]
  exact label.trans_lt ((Nat.pow_lt_pow_right (by decide : 1<2) strict).trans_le
    (Nat.log2_self_le positive.ne'))

/-- The original mixed-radix encoding separates these labels even though the
moduli grow at half the former binary logarithmic rate. -/
theorem word_injective {F : Coordinates} (mod : F.q = modulus) {p r : ℕ}
    (pp : F.valid p) (rr : F.valid r) (hp : 256 ≤ F.height p) (hr : 256 ≤ F.height r)
    (ps : p ≤ 2^(OneWidth.labels volume (F.height p)))
    (rs : r ≤ 2^(OneWidth.labels volume (F.height r)))
    (eq : F.word p=F.word r) : p=r := by
  have qpos (j : ℕ) : 0 < F.q j := by rw [mod]; exact (modulus_spec j).1.pos
  have independent (i j : ℕ) (h : j < i) : Nat.Coprime (F.q i) (F.q j) := by
    rw [mod]
    exact (coprime h).symm
  apply F.word_injective_of_mass qpos independent pp rr _ _ eq
  · rw [mod]
    exact active_label_below_product hp ps
  · rw [mod]
    exact active_label_below_product hr rs

end DenseSidon.MixedRadix.OctaveVolume

#print axioms DenseSidon.MixedRadix.OctaveVolume.geometry
#print axioms DenseSidon.MixedRadix.OctaveVolume.square_separation
#print axioms DenseSidon.MixedRadix.OctaveVolume.active_label_below_product
#print axioms DenseSidon.MixedRadix.OctaveVolume.word_injective
