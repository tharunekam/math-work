prelude
import CollisionClassification

namespace A154258.CollisionBoundary

open A154258.CollisionFacts A154258.CollisionClassification

def small (s t b u : Nat) : Prop :=
  (s=3 ∧ t=3 ∧ b=5 ∧ u=2) ∨
  (s=5 ∧ t=3 ∧ b=6 ∧ u=2) ∨
  (s=5 ∧ t=4 ∧ b=7 ∧ u=2) ∨
  (s=7 ∧ t=4 ∧ b=8 ∧ u=2) ∨
  (s=4 ∧ t=4 ∧ b=6 ∧ u=3) ∨
  (s=6 ∧ t=4 ∧ b=7 ∧ u=3) ∨
  (s=7 ∧ t=5 ∧ b=9 ∧ u=3) ∨
  (s=9 ∧ t=5 ∧ b=10 ∧ u=3) ∨
  (s=5 ∧ t=5 ∧ b=8 ∧ u=4)

def goodSmall (s t b u : Nat) : Prop :=
  (s=5 ∧ t=3 ∧ b=6 ∧ u=2) ∨
  (s=5 ∧ t=4 ∧ b=7 ∧ u=2) ∨
  (s=7 ∧ t=4 ∧ b=8 ∧ u=2) ∨
  (s=6 ∧ t=4 ∧ b=7 ∧ u=3) ∨
  (s=9 ∧ t=5 ∧ b=10 ∧ u=3) ∨
  (s=5 ∧ t=5 ∧ b=8 ∧ u=4)

private theorem small_values {n : Nat} (lo : 2≤n) (hi : n≤10) :
    (n=2 ∧ fib n=1) ∨
    (n=3 ∧ fib n=2) ∨
    (n=4 ∧ fib n=3) ∨
    (n=5 ∧ fib n=5) ∨
    (n=6 ∧ fib n=8) ∨
    (n=7 ∧ fib n=13) ∨
    (n=8 ∧ fib n=21) ∨
    (n=9 ∧ fib n=34) ∨
    (n=10 ∧ fib n=55) := by
  have cases : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem table_3_2 {s b : Nat} (hs : 2≤s) (lt : s<b) (hb : b≤6)
    (h : shift s 3=shift b 2) : small s 3 b 2 := by
  have h' : fib s+4=fib b+1 := h
  have sv := small_values hs (show s≤10 by omega)
  have bv := small_values (show 2≤b by omega) (show b≤10 by omega)
  rcases bv with ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · have e : s=3 := by omega
    subst s
    unfold small
    decide
  · have e : s=5 := by omega
    subst s
    unfold small
    decide
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega

private theorem table_4_2 {s b : Nat} (hs : 2≤s) (lt : s<b) (hb : b≤8)
    (h : shift s 4=shift b 2) : small s 4 b 2 := by
  have h' : fib s+9=fib b+1 := h
  have sv := small_values hs (show s≤10 by omega)
  have bv := small_values (show 2≤b by omega) (show b≤10 by omega)
  rcases bv with ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · have e : s=5 := by omega
    subst s
    unfold small
    decide
  · have e : s=7 := by omega
    subst s
    unfold small
    decide
  · exfalso
    omega
  · exfalso
    omega

private theorem table_4_3 {s b : Nat} (hs : 2≤s) (lt : s<b) (hb : b≤8)
    (h : shift s 4=shift b 3) : small s 4 b 3 := by
  have h' : fib s+9=fib b+4 := h
  have sv := small_values hs (show s≤10 by omega)
  have bv := small_values (show 2≤b by omega) (show b≤10 by omega)
  rcases bv with ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · have e : s=4 := by omega
    subst s
    unfold small
    decide
  · have e : s=6 := by omega
    subst s
    unfold small
    decide
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega

private theorem table_5_2 {s b : Nat} (hs : 2≤s) (lt : s<b) (hb : b≤10)
    (h : shift s 5=shift b 2) : small s 5 b 2 := by
  have h' : fib s+25=fib b+1 := h
  have sv := small_values hs (show s≤10 by omega)
  have bv := small_values (show 2≤b by omega) (show b≤10 by omega)
  rcases bv with ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega

private theorem table_5_3 {s b : Nat} (hs : 2≤s) (lt : s<b) (hb : b≤10)
    (h : shift s 5=shift b 3) : small s 5 b 3 := by
  have h' : fib s+25=fib b+4 := h
  have sv := small_values hs (show s≤10 by omega)
  have bv := small_values (show 2≤b by omega) (show b≤10 by omega)
  rcases bv with ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · have e : s=7 := by omega
    subst s
    unfold small
    decide
  · have e : s=9 := by omega
    subst s
    unfold small
    decide

private theorem table_5_4 {s b : Nat} (hs : 2≤s) (lt : s<b) (hb : b≤10)
    (h : shift s 5=shift b 4) : small s 5 b 4 := by
  have h' : fib s+25=fib b+9 := h
  have sv := small_values hs (show s≤10 by omega)
  have bv := small_values (show 2≤b by omega) (show b≤10 by omega)
  rcases bv with ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩ | ⟨rfl,z⟩
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · have e : s=5 := by omega
    subst s
    unfold small
    decide
  · exfalso
    omega
  · exfalso
    omega

private theorem small_table {s b t u : Nat}
    (hs : 2≤s) (hu : 2≤u) (lt : s<b) (ht : u<t) (sz : t<6) (hb : b≤2*t)
    (h : shift s t=shift b u) : small s t b u := by
  have cases : (t=3 ∧ u=2) ∨ (t=4 ∧ u=2) ∨ (t=4 ∧ u=3) ∨ (t=5 ∧ u=2) ∨ (t=5 ∧ u=3) ∨ (t=5 ∧ u=4) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact table_3_2 hs lt hb h
  · exact table_4_2 hs lt hb h
  · exact table_4_3 hs lt hb h
  · exact table_5_2 hs lt hb h
  · exact table_5_3 hs lt hb h
  · exact table_5_4 hs lt hb h

theorem small_sound {s t b u : Nat} (h : small s t b u) : shift s t=shift b u := by
  rcases h with h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> decide

theorem oriented_iff {s t b u : Nat} (hs : 2≤s) (hu : 2≤u) (ht : u<t) :
    shift s t=shift b u ↔ small s t b u ∨ largeShape s t b u := by
  constructor
  · intro h
    by_cases size : t<6
    · have sb := oriented hu ht h
      have ub := upper hu ht h
      exact Or.inl (small_table hs hu sb ht size ub h)
    · obtain ⟨k,rfl⟩ : ∃ k, t=k+6 := ⟨t-6,by omega⟩
      obtain ⟨eu,e⟩ := (large_exact hs hu ht).1 h
      exact Or.inr ⟨k,rfl,eu,e⟩
  · rintro (a|⟨k,rfl,eu,edges⟩)
    · exact small_sound a
    · exact (large_exact hs hu ht).2 ⟨eu,edges⟩

theorem small_admissible {s t b u : Nat} (h : small s t b u) :
    (admissible s t ∧ admissible b u) ↔ goodSmall s t b u := by
  rcases h with h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> unfold admissible goodSmall <;> decide

theorem finite_shifts {s t b u : Nat} (h : goodSmall s t b u) :
    shift s t=9 ∨ shift s t=14 ∨ shift s t=17 ∨ shift s t=22 ∨ shift s t=30 ∨ shift s t=59 := by
  rcases h with h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> decide

private theorem parity_step (n : Nat) : fib (n+3)%2=fib n%2 := by
  have x : fib (n+3)=fib (n+1)+fib (n+2) := step (n+1)
  rw [x,step n]
  omega

theorem odd_iff : ∀ n : Nat, fib n%2=1 ↔ n%3≠0
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n+3 => by rw [parity_step,Nat.add_mod_right]; exact odd_iff n

theorem good_iff (s t : Nat) : admissible s t ↔ s%3≠0 ∨ t%3≠0 := by
  unfold admissible
  rw [odd_iff,odd_iff]

def goodLarge (s t b u : Nat) : Prop :=
  6≤t ∧ t=u+2 ∧
    ((s+1=2*t ∧ b=2*t) ∨ (s+3=2*t ∧ b+1=2*t ∧ t%3=1))

theorem large_admissible {s t b u : Nat} (h : largeShape s t b u) :
    (admissible s t ∧ admissible b u) ↔ goodLarge s t b u := by
  obtain ⟨k,rfl,rfl,h⟩ := h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [good_iff,good_iff] <;> unfold goodLarge <;> omega

theorem goodSmall_shape {s t b u : Nat} (h : goodSmall s t b u) : small s t b u := by
  rcases h with h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> unfold small <;> decide

theorem goodLarge_shape {s t b u : Nat} (h : goodLarge s t b u) : largeShape s t b u := by
  refine ⟨t-6,?_,?_,?_⟩ <;> unfold goodLarge at h <;> omega

theorem admissible_oriented {s t b u : Nat} (hs : 2≤s) (hu : 2≤u) (ht : u<t) :
    (shift s t=shift b u ∧ admissible s t ∧ admissible b u) ↔
    goodSmall s t b u ∨ goodLarge s t b u := by
  constructor
  · rintro ⟨h,ok⟩
    rcases (oriented_iff hs hu ht).1 h with a | a
    · exact Or.inl ((small_admissible a).1 ok)
    · exact Or.inr ((large_admissible a).1 ok)
  · rintro (a|a)
    · have e := goodSmall_shape a
      exact ⟨small_sound e,(small_admissible e).2 a⟩
    · have e := goodLarge_shape a
      exact ⟨(oriented_iff hs hu ht).2 (Or.inr e),(large_admissible e).2 a⟩

#print axioms oriented_iff
#print axioms admissible_oriented
#print axioms finite_shifts
end A154258.CollisionBoundary

