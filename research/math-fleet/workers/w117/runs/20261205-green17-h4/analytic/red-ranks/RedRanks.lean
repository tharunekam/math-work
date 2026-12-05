import PrefixSemantics

/-! Characterize the increasing list of red positions by its true prefix counters. -/

namespace Green17RedRanks
open Green17Prefix204

def Rank (f : Nat → Bool) (i p : Nat) : Prop := f p=true ∧ count f 0 p=i
def Density (f : Nat → Bool) (n w b : Nat) : Prop :=
  ∀ s : Nat, s+w≤n → b≤count f s w

theorem monotone (f : Nat → Bool) {a b : Nat} (h : a≤b) : count f 0 a≤count f 0 b := by
  have j := count_join f 0 a (b-a)
  rw [show a+(b-a)=b by omega] at j
  omega

theorem after {f : Nat → Bool} {i p : Nat} (r : Rank f i p) :
    count f 0 (p+1)=i+1 := by
  obtain ⟨red,before⟩ := r
  simp [count,Nat.zero_add,red,before]

theorem exists_at (f : Nat → Bool) (n i : Nat) (h : i<count f 0 n) :
    ∃ p : Nat, p<n ∧ Rank f i p := by
  induction n with
  | zero => simp [count] at h
  | succ n ih =>
    by_cases low : i<count f 0 n
    · obtain ⟨p,hp,r⟩ := ih low
      exact ⟨p,by omega,r⟩
    · cases bit : f n with
      | false => simp [count,Nat.zero_add,bit] at h; omega
      | true =>
        have eqn : i=count f 0 n := by simp [count,Nat.zero_add,bit] at h; omega
        exact ⟨n,by omega,bit,eqn.symm⟩

theorem pos_lt_of_rank_lt {f : Nat → Bool} {i j p q : Nat}
    (a : Rank f i p) (b : Rank f j q) (h : i<j) : p<q := by
  apply Nat.lt_of_not_ge
  intro failure
  have m := monotone f (show q≤p by omega)
  rw [a.2,b.2] at m
  omega

theorem rank_lt_of_pos_lt {f : Nat → Bool} {i j p q : Nat}
    (a : Rank f i p) (b : Rank f j q) (h : p<q) : i<j := by
  have m := monotone f (show p+1≤q by omega)
  rw [after a,b.2] at m
  omega

theorem unique {f : Nat → Bool} {i p q : Nat} (a : Rank f i p) (b : Rank f i q) : p=q := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro no
    exact (Nat.lt_irrefl i) (rank_lt_of_pos_lt b a (by omega))
  · apply Nat.le_of_not_gt
    intro no
    exact (Nat.lt_irrefl i) (rank_lt_of_pos_lt a b (by omega))

theorem from_start {f : Nat → Bool} {n w b i p : Nat} (d : Density f n w b)
    (fits : w≤n) (r : Rank f i p) (before : i<b) : p<w := by
  apply Nat.lt_of_not_ge
  intro no
  have win := d 0 (by omega)
  have m := monotone f (show w≤p by omega)
  rw [r.2] at m
  omega

theorem gap {f : Nat → Bool} {n w b i j p q : Nat} (d : Density f n w b)
    (a : Rank f i p) (x : Rank f j q) (inside : q<n) (delta : j≤i+b) : q≤p+w := by
  apply Nat.le_of_not_gt
  intro no
  have win := d (p+1) (by omega)
  have m := monotone f (show (p+1)+w≤q by omega)
  have split := count_join f 0 (p+1) w
  simp only [Nat.zero_add] at split
  rw [after a] at split
  rw [x.2] at m
  omega

theorem to_end {f : Nat → Bool} {n w b k i p : Nat} (d : Density f n w b)
    (fits : w≤n) (r : Rank f i p) (cap : count f 0 n≤k) (remaining : k≤i+b) : n-w≤p := by
  apply Nat.le_of_not_gt
  intro no
  have win := d (n-w) (by omega)
  have m := monotone f (show p+1≤n-w by omega)
  rw [after r] at m
  have split := count_join f 0 (n-w) w
  rw [show n-w+w=n by omega,Nat.zero_add] at split
  omega

#print axioms exists_at
#print axioms unique
#print axioms from_start
#print axioms gap
#print axioms to_end
end Green17RedRanks
