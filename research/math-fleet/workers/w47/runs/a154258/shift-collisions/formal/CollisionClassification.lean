prelude
import CollisionFacts

namespace A154258.CollisionClassification

open A154258.CollisionFacts

def shift (s t : Nat) : Nat := fib s+sq t

def admissible (s t : Nat) : Prop := fib s%2=1 ∨ fib t%2=1

def largeShape (s t b u : Nat) : Prop :=
  ∃ k, t=k+6 ∧ u=k+4 ∧
    ((s=2*k+11 ∧ b=2*k+12) ∨ (s=2*k+9 ∧ b=2*k+11))

theorem oriented {s t b u : Nat} (hu : 2≤u) (ht : u<t)
    (h : shift s t=shift b u) : s<b := by
  by_cases z : s<b
  · exact z
  · have x := mono (show b≤s by omega)
    have y := sq_strict hu ht
    unfold shift at h
    omega

theorem upper {s t b u : Nat} (hu : 2≤u) (ht : u<t) (h : shift s t=shift b u) :
    b≤2*t := by
  have sb := oriented hu ht h
  obtain ⟨k,rfl⟩ : ∃ k, t=k+2 := ⟨t-2,by omega⟩
  have odd : fib (2*k+3)=sq (k+1)+sq (k+2) := by
    have x := (two (k+1)).1
    rw [show 2*(k+1)+1=2*k+3 by omega] at x
    exact x
  have positive : 0<sq (k+1) := Nat.mul_pos (pos_succ k) (pos_succ k)
  by_cases big : 2*(k+2)<b
  · obtain ⟨v,rfl⟩ : ∃ v, b=v+2 := ⟨b-2,by omega⟩
    have a := mono (show s≤v+1 by omega)
    have c := mono (show 2*k+3≤v by omega)
    have e : fib (v+2)=fib v+fib (v+1) := step v
    unfold shift at h
    omega
  · omega

theorem large_exact {s b u k : Nat} (hs : 2≤s) (hu : 2≤u) (ht : u<k+6) :
    shift s (k+6)=shift b u ↔
    u=k+4 ∧ ((s=2*k+11 ∧ b=2*k+12) ∨ (s=2*k+9 ∧ b=2*k+11)) := by
  obtain ⟨odd,square,gap,below,twice,previous,middle⟩ := profile k
  have p₅ : 0<sq (k+5) := Nat.mul_pos (pos (by omega)) (pos (by omega))
  have p₃ : 0<sq (k+3) := Nat.mul_pos (pos (by omega)) (pos (by omega))
  have g₅ : 0<fib (k+5)*fib (k+2) := Nat.mul_pos (pos (by omega)) (pos (by omega))
  have g₄ : 0<fib (k+4)*fib (k+1) := Nat.mul_pos (pos (by omega)) (pos (by omega))
  have up : fib (2*k+12)=fib (2*k+10)+fib (2*k+11) := step (2*k+10)
  constructor
  · intro h
    have sb := oriented hu ht h
    have bound := upper hu ht h
    have cap := sq_mono (show u≤k+5 by omega)
    unfold shift at h
    have low : 2*k+10≤b := by
      by_cases e : b≤2*k+9
      · have := mono e
        omega
      · omega
    have choice : b=2*k+12 ∨ b=2*k+11 ∨ b=2*k+10 := by omega
    rcases choice with rfl | rfl | rfl
    · have e : s=2*k+11 := by
        by_cases small : s≤2*k+10
        · have := mono small
          omega
        · omega
      subst s
      exact ⟨sq_index_eq hu (by omega) (by omega),Or.inl ⟨rfl,rfl⟩⟩
    · have lhs : fib s=sq (k+5)+sq u := by omega
      have l := index_lt (show fib (2*k+8)<fib s by omega)
      have r := index_lt (show fib s<fib (2*k+10) by omega)
      have e : s=2*k+9 := by omega
      subst s
      exact ⟨sq_index_eq hu (by omega) (by omega),Or.inr ⟨rfl,rfl⟩⟩
    · have p := pos (show 0<s by omega)
      have e : u=k+5 := by
        by_cases small : u≤k+4
        · have := sq_mono small
          omega
        · omega
      subst u
      have cmp := sq_strict (show 2≤k+3 by omega) (show k+3<k+4 by omega)
      have l := index_lt (show fib (2*k+7)<fib s by omega)
      have r := index_lt (show fib s<fib (2*k+8) by omega)
      omega
  · rintro ⟨rfl,caseA|caseB⟩
    · obtain ⟨rfl,rfl⟩ := caseA
      unfold shift
      omega
    · obtain ⟨rfl,rfl⟩ := caseB
      unfold shift
      omega

#print axioms upper
#print axioms large_exact
end A154258.CollisionClassification

