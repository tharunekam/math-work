prelude
import RamseyUniversalityPacking
import RamseyUniversalityScale

namespace Erdos77Universality

/-- The classical first-moment bound on a Ramsey-critical graph supplies the
half exponent (k-2)/2, yielding the better dyadic cutoff 16,384. -/
theorem dyadic_half (b : Nat) (hb : 14≤b) : 2*(thresholdBits b+1)+2≤2^b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have step : 2*(thresholdBits (14+(n+1))+1)+2≤2*(2*(thresholdBits (14+n)+1)+2) := by
      simp only [thresholdBits,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
      omega
    have eq : 2*(2^(14+n))=2^(14+(n+1)) := by
      rw [show 14+(n+1)=(14+n)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans step (eq ▸ Nat.mul_le_mul_left 2 ih)

theorem threshold_lt_half (k : Nat) (hk : 16384≤k) : thresholdBits k.log2<(k-2)/2 := by
  have hn : k≠0 := by omega
  have b : 14≤k.log2 := (Nat.le_log2 hn).mpr hk
  have e := Nat.le_trans (dyadic_half _ b) (Nat.log2_self_le hn)
  omega

/-- A family of q arbitrary (and possibly different) 17-vertex patterns,
with pairwise disjoint vertex images and exact colors in each copy, fits
once the displayed number of vertices is available. -/
theorem pack_seventeen {V : Type} (R : V → V → Bool) (k : Nat) (hk : 17≤k)
    (q : Nat) (H : Fin q → Fin 17 → Fin 17 → Bool) (S : List V) (uniq : S.Nodup)
    (cap : ∀ c L, Mono R c S L → L.length≤k)
    (large : 2^(thresholdBits k.log2)+17*(q-1)≤S.length) :
    ∃ e : Fin q → Fin 17 → V, (∀ j i, e j i∈S) ∧
      (∀ j i l, i≠l → e j i≠e j l) ∧ (∀ j l, j≠l → ∀ u v, e j u≠e l v) ∧
      ∀ j u v, u.val<v.val → R (e j u) (e j v)=H j u v := by
  let b := k.log2
  let C := 2^(b+1)
  have bound : k<C := (Nat.log2_lt (by omega : k≠0)).mp (Nat.lt_succ_self _)
  have gap : k*k<2^((b+1)*2) := by
    rw [Nat.pow_mul,Nat.pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt bound bound
  exact disjoint_patterns R k C ((b+1)*2) (by decide) (Nat.pow_pos (by decide))
    bound (Nat.le_trans hk (Nat.le_of_lt bound)) gap q H S uniq cap
    (Nat.le_trans (Nat.add_le_add_right (seventeen_threshold b) _) large)

/-- In the order range supplied by the Erdős first-moment bound, at least
ceil(|S|/34) prescribed vertex-disjoint induced copies fit into the host. -/
theorem half_order_packing {V : Type} (R : V → V → Bool) (k : Nat) (hk : 16384≤k)
    (S : List V) (uniq : S.Nodup) (cap : ∀ c L, Mono R c S L → L.length≤k)
    (large : 2^((k-2)/2)≤S.length) (H : Fin ((S.length+33)/34) → Fin 17 → Fin 17 → Bool) :
    ∃ e : Fin ((S.length+33)/34) → Fin 17 → V, (∀ j i, e j i∈S) ∧
      (∀ j i l, i≠l → e j i≠e j l) ∧ (∀ j l, j≠l → ∀ u v, e j u≠e l v) ∧
      ∀ j u v, u.val<v.val → R (e j u) (e j v)=H j u v := by
  have ex := Nat.pow_le_pow_right (by decide : 0<2) (threshold_lt_half k hk)
  rw [Nat.pow_succ] at ex
  have half := Nat.le_trans ex large
  apply pack_seventeen R k (by omega) _ H S uniq cap
  omega

end Erdos77Universality
#print axioms Erdos77Universality.dyadic_half
#print axioms Erdos77Universality.threshold_lt_half
#print axioms Erdos77Universality.pack_seventeen
#print axioms Erdos77Universality.half_order_packing
