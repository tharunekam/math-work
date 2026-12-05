import AdaptiveClocks
import TwoJumpMarks

/-! Absolute clock bounds for constant runs in the genuine single-seed Rule 30 orbit. -/
namespace Rule30AdaptiveRun
open Rule30LeftClocks Rule30PairSeparation Rule30SettledRun

/-- The first two coordinates are immediately outside the moving edge. -/
def site (x : Nat → Int → Bool) (j t : Nat) := x t ((j:Int)-2-(t:Int))

theorem site_base (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x) (law : RuleLaw x)
    (t : Nat) : site x 0 t=false ∧ site x 1 t=false := by
  constructor <;> apply Rule30WhiteGap.outside x law seed t _ <;> omega

theorem site_chain (x : Nat → Int → Bool) (law : RuleLaw x) : Chain (site x) := by
  intro j t
  unfold site
  rw [law]
  rw [show ((j+2:Nat):Int)-2-((t+1:Nat):Int)-1=(j:Int)-2-(t:Int) by omega,
      show ((j+2:Nat):Int)-2-((t+1:Nat):Int)=((j+1:Nat):Int)-2-(t:Int) by omega,
      show ((j+1:Nat):Int)-2-(t:Int)+1=((j+2:Nat):Int)-2-(t:Int) by omega]

private theorem pair_shape (x : Nat → Int → Bool) (j t : Nat) :
    orbitPair x j t=(site x j t,site x (j+1) t) := by
  unfold site orbitPair
  rw [show ((j+1:Nat):Int)-2=(j:Int)-1 by omega]

private theorem pair_clock (x : Nat → Int → Bool) (h T p a j : Nat)
    (pref : Prefix (site x) h T p) (settled : T≤a) (inside : j+1≤h) (t : Nat) :
    orbitPair x j (a+t+p)=orbitPair x j (a+t) := by
  rw [pair_shape,pair_shape,pref j (by omega) (a+t) (by omega),
    pref (j+1) inside (a+t) (by omega)]

private theorem actual_mark (x : Nat → Int → Bool) (a i : Nat) (lo : 2≤i)
    (off : site x i a=false) (on : site x (i+2) a=true) : Mark x a (i-2) := by
  unfold Mark
  unfold site at off on
  rw [show ((i-2:Nat):Int)-(a:Int)=(i:Int)-2-(a:Int) by omega,
    show ((i-2:Nat):Int)+2-(a:Int)=((i+2:Nat):Int)-2-(a:Int) by omega]
  exact ⟨off,on⟩

theorem run_le_from_clock (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x) (law : RuleLaw x)
    (a K n : Nat) (b : Bool)
    (age : 8*clock (site x) (K+2)*(K+8*clock (site x) (K+2)+8)≤a)
    (run : ∀t<n, x (a+t) 0=b) : n≤a-K := by
  let v := site x
  let k := K+2
  let P := clock v k
  let h := K+8*P+6
  have pos : 0<P := clock_pos v k
  have outer : 8*P*(h+2)≤a := age
  have cover : h+2≤a := by
    have t := Nat.mul_le_mul_right (h+2) (show 1≤8*P by omega)
    simp only [Nat.one_mul] at t
    omega
  have base := site_base x seed law
  have chain := site_chain x law
  rcases two_crossings v k h (by dsimp [k,h]; omega) with small | large
  · let p := clock v h
    have ppos : 0<p := clock_pos v h
    have lim : p≤2*P := small
    have mul : h*p≤8*P*(h+2) := by
      rw [Nat.mul_comm h p]
      exact Nat.mul_le_mul (by omega) (by omega)
    have pref := prefix_bound v base chain h
    have inside (i : Nat) (hi : i≤K+4*(p+1)+1) (t : Nat) :
        orbitPair x i (a+t+p)=orbitPair x i (a+t) :=
      pair_clock x h (h*p) p a i pref (by omega) (by dsimp [h]; omega) t
    cases b with
    | false => exact settled_white x seed law a K p n ppos (by dsimp [h] at cover; omega) inside run
    | true => exact settled_black x seed law a K p n ppos (by dsimp [h] at cover; omega)
        (fun i hi => inside i (by omega)) run
  · obtain ⟨i,j,ki,ij,jh,bi,bj,cj⟩ := large
    let p := clock v (j+2)
    have ppos : 0<p := clock_pos v (j+2)
    have lim : p≤8*P := cj
    have mul : (j+2)*p≤8*P*(h+2) := by
      rw [Nat.mul_comm (j+2) p]
      exact Nat.mul_le_mul lim (by omega)
    have pref := prefix_bound v base chain (j+2)
    have both (s : Nat) (lo : k≤s) (hi : s≤j)
        (bad : ¬EventuallyPeriodic (v (s+1)) (clock v s)) : Mark x a (s-2) := by
      obtain ⟨T,off,on⟩ := jump_marks base chain s bad
      exact actual_mark x a s (by dsimp [k] at lo; omega)
        (constant_from_cycle ppos (pref s (by omega)) off a (by omega))
        (constant_from_cycle ppos (pref (s+2) (by omega)) on a (by omega))
    have first := both i ki (by omega) bi
    have second := both j (by omega) (Nat.le_refl _) bj
    cases b with
    | false =>
      exact white_two_marks x seed law a K n (i-2) (j-2) (by dsimp [k] at ki; omega)
        (by dsimp [k] at ki; omega) (by omega) first second run
    | true => exact black_one_mark x law a K n (j-2) (by dsimp [k] at ki; omega) (by omega) second run

end Rule30AdaptiveRun
#print axioms Rule30AdaptiveRun.site_base
#print axioms Rule30AdaptiveRun.site_chain
#print axioms Rule30AdaptiveRun.run_le_from_clock
