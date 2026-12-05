import SettledRun

/-! Two permanent zero/one markers separated by two spatial steps defeat
both possible finite center-run profiles at arbitrary offsets. -/
namespace Rule30SettledRun
open Rule30PairSeparation Rule30WhiteProfile

def Mark (x : Nat → Int → Bool) (t j : Nat) :=
  x t ((j:Int)-(t:Int))=false ∧ x t ((j:Int)+2-(t:Int))=true

private theorem unique_gap (d m : Nat) (on : pattern d (m+1)=true)
    (off : pattern d ((m+2)+1)=false) : m=d := by
  by_cases e : m=d
  · exact e
  have law : d<m ∧ m%2=1 := by simpa [pattern,e] using on
  have far : d<m+2 := by omega
  have odd : (m+2)%2=1 := by omega
  simp [pattern,far,odd] at off

theorem white_two_marks (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x)
    (law : RuleLaw x) (a K n i j : Nat) (ki : K≤i) (ij : i<j) (ja : j+2≤a)
    (mi : Mark x a i) (mj : Mark x a j) (run : ∀k<n, x (a+k) 0=false) : n≤a-K := by
  by_cases easy : n≤a-K
  · exact easy
  have zero : x a 0=false := run 0 (by omega)
  obtain ⟨d,_,front⟩ := Rule30WhiteGap.first_on (fun t : Nat => x a (t:Int)) a
    (Rule30WhiteGap.edges x law seed a).2
  have pos : 0<d := by
    by_cases e : d=0
    · subst d
      have b : x a 0=true := front.2
      rw [b] at zero
      contradiction
    · omega
  have locate (s : Nat) (lo : K≤s) (hi : s+2≤a) (mark : Mark x a s) : a-(s+2)=d := by
    let m := a-(s+2)
    have first := forced_initial x law pos front run m (by dsimp [m]; omega)
    have second := forced_initial x law pos front run (m+2) (by dsimp [m]; omega)
    rw [show -(m:Int)=(s:Int)+2-(a:Int) by dsimp [m]; omega,mark.2] at first
    rw [show -((m+2:Nat):Int)=(s:Int)-(a:Int) by dsimp [m]; omega,mark.1] at second
    exact unique_gap d m first.symm second.symm
  have one := locate i ki (by omega) mi
  have two := locate j (by omega) ja mj
  omega

theorem black_one_mark (x : Nat → Int → Bool) (law : RuleLaw x) (a K n j : Nat)
    (low : K≤j) (hi : j+2≤a) (m : Mark x a j)
    (run : ∀k<n, x (a+k) 0=true) : n≤a-K := by
  by_cases easy : n≤a-K
  · exact easy
  let r := a-(j+2)
  have on := (Rule30BlackGap.forced x law a n run r 0 (by dsimp [r]; omega)).1
  have off := (Rule30BlackGap.forced x law a n run (r+2) 0 (by dsimp [r]; omega)).1
  simp only [Nat.add_zero] at on off
  rw [show -(r:Int)=(j:Int)+2-(a:Int) by dsimp [r]; omega,m.2] at on
  rw [show -((r+2:Nat):Int)=(j:Int)-(a:Int) by dsimp [r]; omega,m.1] at off
  have parity : (r+2)%2=r%2 := by omega
  rw [parity,←on] at off
  contradiction

end Rule30SettledRun
#print axioms Rule30SettledRun.white_two_marks
#print axioms Rule30SettledRun.black_one_mark
