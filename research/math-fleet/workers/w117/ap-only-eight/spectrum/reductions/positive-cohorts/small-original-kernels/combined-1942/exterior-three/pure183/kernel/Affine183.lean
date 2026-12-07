import Catalogue183

namespace W117Catalogue183
open W117Pure183

theorem translated_legal {n s : Nat} {f : Nat → Bool} (legal : Legal n f) (fits : s + 183 ≤ n) :
    Legal 183 (fun i => f (s+i)) := by
  constructor
  · intro a d hd fit h0 h1 h2
    apply legal.1 (s+a) d hd (by omega) h0
    · simpa only [Nat.add_assoc] using h1
    · simpa only [Nat.add_assoc] using h2
  · intro a d hd fit
    obtain ⟨t,ht,hr⟩ := legal.2 (s+a) d hd (by omega)
    exact ⟨t,ht,by simpa only [Nat.add_assoc] using hr⟩

theorem reversed_legal {f : Nat → Bool} (legal : Legal 183 f) :
    Legal 183 (fun i => f (182-i)) := by
  constructor
  · intro a d hd fit h0 h1 h2
    have p1 : 182-(a+2*d)+d = 182-(a+d) := by omega
    have p2 : 182-(a+2*d)+2*d = 182-a := by omega
    exact legal.1 (182-(a+2*d)) d hd (by omega) h2 (by simpa only [p1] using h1)
      (by simpa only [p2] using h0)
  · intro a d hd fit
    obtain ⟨t,ht,red⟩ := legal.2 (182-(a+16*d)) d hd (by omega)
    have limit : t*d ≤ 16*d := Nat.mul_le_mul_right d (by omega)
    have eq : 182-(a+(16-t)*d) = 182-(a+16*d)+t*d := by
      rw [Nat.sub_mul]
      omega
    exact ⟨16-t,by omega,by simpa only [eq] using red⟩

theorem original_placements {n s m : Nat} {f : Nat → Bool} (legal : Legal n f)
    (fits : s+183 ≤ n) (hm : m < 8192) (forbidden_mask : forbidden m = true) :
    (¬ ∀ i ∈ seedList m, f (s+i) = true) ∧ (¬ ∀ i ∈ seedList m, f (s+(182-i)) = true) := by
  have impossible : ¬ Realizes 183 m := by
    intro h
    have h' := (spectrum m hm).mp h
    simp [forbidden_mask] at h'
  have forward := translated_legal legal fits
  exact ⟨fun red => impossible ⟨_,forward,red⟩,fun red => impossible ⟨_,reversed_legal forward,red⟩⟩

end W117Catalogue183
#print axioms W117Catalogue183.original_placements
