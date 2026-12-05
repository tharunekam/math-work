prelude
import Init.Omega
import Init.Data.Nat.Div.Lemmas

namespace WheelCover

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p

theorem prime_divisor (n : Nat) : 2 ≤ n → ∃ p, Prime p ∧ p ≤ n ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hn' : Prime n
    · exact ⟨n, hn', Nat.le_refl _, Nat.dvd_refl _⟩
    · have smaller : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
        apply Classical.byContradiction
        intro h
        exact hn' ⟨hn, fun d hd hlt hdvd => h ⟨d, hd, hlt, hdvd⟩⟩
      obtain ⟨d, hd, hlt, hdvd⟩ := smaller
      obtain ⟨p, hp, hpd, hdiv⟩ := ih d hlt hd
      exact ⟨p,hp,Nat.le_trans hpd (Nat.le_of_lt hlt),Nat.dvd_trans hdiv hdvd⟩

def Cong (p a b : Nat) : Prop := (a ≤ b ∧ p ∣ b-a) ∨ (b ≤ a ∧ p ∣ a-b)

theorem cong_refl (p a : Nat) : Cong p a a := by
  exact Or.inl ⟨Nat.le_refl _, by simp⟩

theorem symmetric_cover (y x q r : Nat) (hy : 2 ≤ y) (yq : y < q) (yr : y < r)
    (qx : q ≤ x) (rx : r ≤ x) (hq : Prime q) (hr : Prime r) (qr : q ≠ r) :
    ∃ a : Nat → Nat, ∀ m, 1 ≤ m → m ≤ 2*y+1 → ∃ p, p ≤ x ∧ Prime p ∧ Cong p m (a p) := by
  let c := y+1
  let a := fun p : Nat => if p=q then y else if p=r then y+2 else c
  have small (p : Nat) (hp : p ≤ y) : a p = c := by
    have nq : p ≠ q := by omega
    have nr : p ≠ r := by omega
    simp [a,nq,nr]
  have two : Prime 2 := ⟨by decide, fun d hd hlt _ => by omega⟩
  refine ⟨a,?_⟩
  intro m lo hi
  by_cases left : m=y
  · subst m
    exact ⟨q,qx,hq,by simpa [a] using cong_refl q y⟩
  by_cases right : m=y+2
  · subst m
    exact ⟨r,rx,hr,by simpa [a,Ne.symm qr] using cong_refl r (y+2)⟩
  by_cases mid : m=c
  · subst m
    exact ⟨2,by omega,two,by rw [small 2 hy]; exact cong_refl _ _⟩
  by_cases low : m<c
  · obtain ⟨p,hp,ple,hd⟩ := prime_divisor (c-m) (by dsimp [c] at *; omega)
    have py : p≤y := by dsimp [c] at *; omega
    exact ⟨p,by omega,hp,by rw [small p py]; exact Or.inl ⟨Nat.le_of_lt low,hd⟩⟩
  · obtain ⟨p,hp,ple,hd⟩ := prime_divisor (m-c) (by dsimp [c] at *; omega)
    have py : p≤y := by dsimp [c] at *; omega
    exact ⟨p,by omega,hp,by rw [small p py]; exact Or.inr ⟨by omega,hd⟩⟩

end WheelCover

#print axioms WheelCover.prime_divisor
#print axioms WheelCover.cong_refl
#print axioms WheelCover.symmetric_cover
