import PeriodicPatch
import SeedWhite18
import SeedBlack22

/-! Center-run bounds from any sufficiently broad settled moving prefix. -/
namespace Rule30SettledRun
open Rule30PairSeparation Rule30WhiteProfile

private def chess (bit : Int) (_ : Nat) (z : Int) := decide (z%2=bit)

private theorem chess_law (bit : Int) (hb : bit=0 ∨ bit=1) : RuleLaw (chess bit) := by
  intro t z
  by_cases e : z%2=0
  · have l : (z-1)%2=1 := by omega
    have r : (z+1)%2=1 := by omega
    rcases hb with h|h <;> subst bit <;> simp [chess,e,l,r]
  · have c : z%2=1 := by omega
    have l : (z-1)%2=0 := by omega
    have r : (z+1)%2=0 := by omega
    rcases hb with h|h <;> subst bit <;> simp [chess,c,l,r]

theorem settled_white (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x)
    (law : RuleLaw x) (a K p n : Nat) (hp : 0<p) (high : K+4*(p+1)≤a)
    (clock : ∀i, i≤K+4*(p+1)+1 → ∀t, orbitPair x i (a+t+p)=orbitPair x i (a+t))
    (run : ∀k<n, x (a+k) 0=false) : n≤a-K := by
  by_cases easy : n≤a-K
  · exact easy
  have zero : x a 0=false := run 0 (by omega)
  obtain ⟨d,_,front⟩ := Rule30WhiteGap.first_on (fun j : Nat => x a (j:Int)) a
    (Rule30WhiteGap.edges x law seed a).2
  have positive : 0<d := by
    by_cases e : d=0
    · subst d
      have b : x a 0=true := front.2
      rw [b] at zero
      contradiction
    · omega
  let w := 2*(p+1)
  by_cases left : d≤a-(K+w)
  · have fail := no_periodic_patch x (chess 1) seed law (chess_law 1 (Or.inr rfl))
      a K (K+w-1) p 1 hp (by decide) (by dsimp [w]; omega)
      (fun i hi => clock i (by dsimp [w] at hi; omega)) (fun _ _ => rfl)
    apply False.elim (fail ?_)
    intro z lo hi
    let m := (-z).toNat
    have mn : m<n := by dsimp [m,w] at *; omega
    have dm : d<m := by dsimp [m,w] at *; omega
    have nz : -(m:Int)=z := by dsimp [m,w] at *; omega
    have f := forced_initial x law positive front run m mn
    rw [nz] at f
    rw [f]
    by_cases odd : m%2=1
    · have zmod : z%2=1 := by omega
      simp [pattern,chess,odd,dm,zmod]
    · have zmod : z%2≠1 := by omega
      simp [pattern,chess,odd,show m≠d by omega,zmod]
  · have fail := no_periodic_patch x (fun _ _ => false) seed law (fun _ _ => rfl)
      a (K+w+1) (K+2*w) p 1 hp (by decide) (by dsimp [w]; omega)
      (fun i hi => clock i (by dsimp [w] at hi; omega)) (fun _ _ => rfl)
    apply False.elim (fail ?_)
    intro z lo hi
    let m := (-z).toNat
    have mn : m<n := by dsimp [m,w] at *; omega
    have md : m<d := by dsimp [m,w] at *; omega
    have nz : -(m:Int)=z := by dsimp [m,w] at *; omega
    have f := forced_initial x law positive front run m mn
    rw [nz] at f
    rw [f]
    simp [pattern,show m≠d by omega,show ¬d<m by omega]

theorem settled_black (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x)
    (law : RuleLaw x) (a K p n : Nat) (hp : 0<p) (high : K+2*(p+1)≤a)
    (clock : ∀i, i≤K+2*(p+1) → ∀t, orbitPair x i (a+t+p)=orbitPair x i (a+t))
    (run : ∀k<n, x (a+k) 0=true) : n≤a-K := by
  by_cases easy : n≤a-K
  · exact easy
  have fail := no_periodic_patch x (chess 0) seed law (chess_law 0 (Or.inl rfl))
    a K (K+2*(p+1)-1) p 1 hp (by decide) (by omega)
    (fun i hi => clock i (by omega)) (fun _ _ => rfl)
  apply False.elim (fail ?_)
  intro z lo hi
  let m := (-z).toNat
  have p := (Rule30BlackGap.forced x law a n run m 0 (by dsimp [m]; omega)).1
  have nz : -(m:Int)=z := by dsimp [m]; omega
  rw [nz] at p
  simp only [Nat.add_zero] at p
  rw [p]
  by_cases even : m%2=0
  · have zmod : z%2=0 := by omega
    simp [chess,even,zmod]
  · have zmod : z%2≠0 := by omega
    simp [chess,even,zmod]

end Rule30SettledRun
#print axioms Rule30SettledRun.settled_white
#print axioms Rule30SettledRun.settled_black
