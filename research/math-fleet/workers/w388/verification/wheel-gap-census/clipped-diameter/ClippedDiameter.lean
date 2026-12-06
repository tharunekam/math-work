import AdmissibleIncrement
import CanonicalEndpoints

/-! The exact one-sided survivor-capacity threshold using only the prescribed old primes. -/
namespace WheelClipped
open WheelAdmissible WheelBoundary

def AdmissibleBelow (x : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ≤ x, p.Prime → ∃ r < p, ∀ n ∈ S, ¬ n ≡ r [MOD p]

def HasWidth (x k d : ℕ) : Prop :=
  ∃ b : ℕ, ∃ S : Finset ℕ, S.card = k ∧ AdmissibleBelow x S ∧ S ⊆ Finset.Icc b (b+d)

private theorem some_width (x k : ℕ) : ∃ d, HasWidth x k d := by
  classical
  let e : ℕ ↪ ℕ := ⟨fun j => j*primorial x,
    fun _ _ h => Nat.eq_of_mul_eq_mul_right (primorial_pos x) h⟩
  let S := (Finset.range k).map e
  refine ⟨k*primorial x,0,S,by simp [S],?_,?_⟩
  · intro p px hp
    refine ⟨1,hp.one_lt,?_⟩
    intro n hn bad
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hn
    have div : p ∣ j*primorial x := (hp.dvd_primorial_iff.mpr px).trans (dvd_mul_left _ _)
    have zero := Nat.modEq_zero_iff_dvd.mpr div
    have absurd : 0 ≡ 1 [MOD p] := zero.symm.trans bad
    have contradiction : 0 = 1 := by
      simpa only [Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt hp.one_lt] using absurd
    omega
  · intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,by
      change j*primorial x ≤ 0+k*primorial x
      rw [Nat.zero_add]
      exact Nat.mul_le_mul_right (primorial x) (Finset.mem_range.mp hj).le⟩

noncomputable def diameter (x k : ℕ) : ℕ := by
  classical
  exact Nat.find (some_width x k)

theorem diameter_witness (x k : ℕ) : HasWidth x k (diameter x k) := by
  classical
  exact Nat.find_spec (some_width x k)

theorem diameter_le {x k d : ℕ} (h : HasWidth x k d) : diameter x k ≤ d := by
  classical
  exact Nat.find_min' (some_width x k) h

theorem below_eq_full {x : ℕ} {S : Finset ℕ} (small : S.card ≤ x) :
    AdmissibleBelow x S ↔ Admissible S := by
  classical
  constructor
  · intro h p hp
    by_cases old : p ≤ x
    · exact h p old hp
    · let R := S.image (fun n => n%p)
      have fewer : R.card < (Finset.range p).card := by
        have count : R.card ≤ S.card := Finset.card_image_le
        rw [Finset.card_range]
        omega
      obtain ⟨r,hr,missing⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
      have rp := Finset.mem_range.mp hr
      refine ⟨r,rp,?_⟩
      intro n hn hit
      exact missing (Finset.mem_image.mpr
        ⟨n,hn,by simpa only [Nat.ModEq,Nat.mod_eq_of_lt rp] using hit⟩)
  · exact fun h p _ hp => h p hp

theorem equals_full {x k : ℕ} (old : k ≤ x) : diameter x k = minDiameter k := by
  classical
  let W := {d : ℕ | ∃ b : ℕ, ∃ S : Finset ℕ, S.card = k ∧ Admissible S ∧ S ⊆ Finset.Icc b (b+d)}
  have iffWidth (d : ℕ) : HasWidth x k d ↔ d ∈ W := by
    constructor
    · rintro ⟨b,S,count,good,inside⟩
      exact ⟨b,S,count,(below_eq_full (x := x) (S := S) (by omega)).mp good,inside⟩
    · rintro ⟨b,S,count,good,inside⟩
      exact ⟨b,S,count,(below_eq_full (x := x) (S := S) (by omega)).mpr good,inside⟩
  have present := (iffWidth _).mp (diameter_witness x k)
  change diameter x k = sInf W
  apply le_antisymm
  · exact le_csInf ⟨_,present⟩ (fun d hd => diameter_le ((iffWidth d).mpr hd))
  · exact csInf_le (show BddBelow W from ⟨0,fun _ _ => Nat.zero_le _⟩) present

/-- Largest uniformly valid interval length leaving at most m old survivors.
The half-open interval has exactly L integer positions, so the endpoint difference is L-1. -/
theorem exact_threshold {x m L : ℕ} :
    L ≤ diameter x (m+1) ↔ ∀ (b : ℕ) (S : Finset ℕ),
      S ⊆ Finset.Ico b (b+L) → AdmissibleBelow x S → S.card ≤ m := by
  classical
  constructor
  · intro cut b S inside good
    by_contra! many
    obtain ⟨T,sub,count⟩ := Finset.exists_subset_card_eq (show m+1 ≤ S.card by omega)
    have Tgood : AdmissibleBelow x T := by
      intro p px hp
      obtain ⟨r,rp,miss⟩ := good p px hp
      exact ⟨r,rp,fun n hn => miss n (sub hn)⟩
    have pos : 0 < L := by
      obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0<T.card by omega)
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp (inside (sub hn))
      omega
    have avail : HasWidth x (m+1) (L-1) := by
      refine ⟨b,T,count,Tgood,?_⟩
      intro n hn
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp (inside (sub hn))
      exact Finset.mem_Icc.mpr ⟨lo,by omega⟩
    have bad := diameter_le avail
    omega
  · intro safe
    by_contra! short
    obtain ⟨b,S,count,good,inside⟩ := diameter_witness x (m+1)
    have sub : S ⊆ Finset.Ico b (b+L) := by
      intro n hn
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (inside hn)
      exact Finset.mem_Ico.mpr ⟨lo,by omega⟩
    have impossible := safe b S sub good
    omega

theorem residual_cap (a : ℕ → ℕ) (x N m : ℕ) :
    (residual a x N (diameter x (m+1))).card ≤ m := by
  apply (exact_threshold.mp (Nat.le_refl (diameter x (m+1)))) (N+1)
  · intro n hn
    obtain ⟨lo,hi,_⟩ := mem_residual.mp hn
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro p px hp
    refine ⟨a p % p,Nat.mod_lt _ hp.pos,?_⟩
    intro n hn bad
    apply (mem_residual.mp hn).2.2
    exact ⟨p,px,hp,by simpa only [Nat.ModEq,Nat.mod_mod] using bad⟩

/-- The cutoff may be smaller than the number of fresh primes. -/
theorem canonical_increment {x z m : ℕ} {P : Finset ℕ} (xz : x≤z)
    (room : m≤P.card) (fresh : ∀ p ∈ P, x<p ∧ p≤z ∧ p.Prime) :
    Erdos687.Y x + diameter x (m+1) ≤ Erdos687.Y z := by
  obtain ⟨a,old⟩ := canonical_attainment x
  obtain ⟨b,_,wide⟩ := patch xz old fresh ((residual_cap a x (Erdos687.Y x) m).trans room)
  exact le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues z n})
    ⟨primorial z,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩
    (show Green46.IsCoveredByResidues z (Erdos687.Y x+diameter x (m+1)) from ⟨b,wide⟩)

#print axioms diameter_witness
#print axioms diameter_le
#print axioms below_eq_full
#print axioms equals_full
#print axioms exact_threshold
#print axioms residual_cap
#print axioms canonical_increment

end WheelClipped
