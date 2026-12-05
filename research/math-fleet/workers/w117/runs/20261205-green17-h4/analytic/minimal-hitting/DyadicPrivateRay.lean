import RayShape

/-! An anchored even-step private progression forces two distinct red hits in the interleaved progression. -/
namespace Green17Private
open Green17Embed12

theorem half_column_hits (g : Nat → Bool) (middle : g 17=false)
    (evenBlue : ∀ k : Nat, 0<k → k≤16 → g (2*k)=false)
    (left : ∃ j : Nat, j<17 ∧ g (1+j)=true)
    (right : ∃ j : Nat, j<17 ∧ g (17+j)=true) :
    (∃ t : Nat, t<8 ∧ g (1+2*t)=true) ∧ (∃ t : Nat, t<8 ∧ g (19+2*t)=true) := by
  have locate (j : Nat) (lim : j<17) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 := by omega
  constructor
  · obtain ⟨j,lim,red⟩ := left
    rcases locate j lim with eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn <;> subst j
    · exact ⟨0,by decide,red⟩
    · change g 2=true at red
      have blue : g 2=false := evenBlue 1 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨1,by decide,red⟩
    · change g 4=true at red
      have blue : g 4=false := evenBlue 2 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨2,by decide,red⟩
    · change g 6=true at red
      have blue : g 6=false := evenBlue 3 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨3,by decide,red⟩
    · change g 8=true at red
      have blue : g 8=false := evenBlue 4 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨4,by decide,red⟩
    · change g 10=true at red
      have blue : g 10=false := evenBlue 5 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨5,by decide,red⟩
    · change g 12=true at red
      have blue : g 12=false := evenBlue 6 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨6,by decide,red⟩
    · change g 14=true at red
      have blue : g 14=false := evenBlue 7 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨7,by decide,red⟩
    · change g 16=true at red
      have blue : g 16=false := evenBlue 8 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · change g 17=true at red
      rw [middle] at red
      contradiction
  · obtain ⟨j,lim,red⟩ := right
    rcases locate j lim with eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn|eqn <;> subst j
    · change g 17=true at red
      rw [middle] at red
      contradiction
    · change g 18=true at red
      have blue : g 18=false := evenBlue 9 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨0,by decide,red⟩
    · change g 20=true at red
      have blue : g 20=false := evenBlue 10 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨1,by decide,red⟩
    · change g 22=true at red
      have blue : g 22=false := evenBlue 11 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨2,by decide,red⟩
    · change g 24=true at red
      have blue : g 24=false := evenBlue 12 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨3,by decide,red⟩
    · change g 26=true at red
      have blue : g 26=false := evenBlue 13 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨4,by decide,red⟩
    · change g 28=true at red
      have blue : g 28=false := evenBlue 14 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨5,by decide,red⟩
    · change g 30=true at red
      have blue : g 30=false := evenBlue 15 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨6,by decide,red⟩
    · change g 32=true at red
      have blue : g 32=false := evenBlue 16 (by decide) (by decide)
      rw [blue] at red
      contradiction
    · exact ⟨7,by decide,red⟩

theorem two_red_in_interleaved_column (f : Nat → Bool) (model : Coloring f) {p h : Nat}
    (ray : HasBoundaryRow f p (2*h)) (start : p<2*h) (room : p+17*(2*h)<278) :
    (∃ t : Nat, t<8 ∧ f (p+(1+2*t)*h)=true) ∧
    (∃ t : Nat, t<8 ∧ f (p+(19+2*t)*h)=true) := by
  let g := fun i => f (p+i*h)
  have step : 0<2*h := ray.2.1
  have halfPos : 0<h := by omega
  have eq17 : 17*(2*h)=34*h := by rw [←Nat.mul_assoc]
  have eq2 : 2*(17*h)=34*h := by rw [←Nat.mul_assoc]
  have bounded : p+34*h<278 := by simpa only [eq17] using room
  have early : f p=true := ray.2.2.2.2.1
  have late : f (p+34*h)=true := by simpa only [eq17] using next_red f model ray start room
  have middle : g 17=false := by
    apply forceFalse
    intro red
    exact model.free p (17*h) (by omega) (by simpa only [eq2] using bounded)
      early red (by simpa only [eq2] using late)
  have evenBlue (k : Nat) (pos : 0<k) (bound : k≤16) : g (2*k)=false := by
    have raised := Nat.mul_pos pos step
    have different : p%(2*h)+k*(2*h)≠p := by rw [Nat.mod_eq_of_lt start]; omega
    have blue := ray.2.2.2.2.2.2.2 k (by omega) different
    have products : k*(2*h)=(2*k)*h := by rw [←Nat.mul_assoc,Nat.mul_comm k 2]
    simpa only [g,Nat.mod_eq_of_lt start,products] using blue
  have hits (s : Nat) (lim : s+16≤34) : ∃ j : Nat, j<17 ∧ g (s+j)=true := by
    have bound := Nat.mul_le_mul_right h lim
    rw [Nat.add_mul] at bound
    obtain ⟨j,small,red⟩ := model.hit (p+s*h) h halfPos (by omega)
    exact ⟨j,small,by simpa only [g,Nat.add_mul,Nat.add_assoc] using red⟩
  exact half_column_hits g middle evenBlue (hits 1 (by decide)) (hits 17 (by decide))

#print axioms two_red_in_interleaved_column
end Green17Private
