module
prelude
public import IntegerRegularObstruction

@[expose] public section
namespace Erdos41.CubicHeightExcess
open CrossingHorizon SlowMinorant SlowMinorantRanks SlowMinorantCubic IntegerRegularObstruction

/-- The floor cube root of n, using a proof-friendly recursion. -/
def height : Nat → Nat
  | 0 => 0
  | n+1 => let r := height n; if (r+1)^3≤n+1 then r+1 else r

theorem floor_spec (n : Nat) : (height n)^3≤n ∧ n<(height n+1)^3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases grow : (height n+1)^3≤n+1
    · rw [height,if_pos grow]
      have eq : (height n+1)^3=n+1 := by omega
      have next := Nat.pow_lt_pow_left (Nat.lt_succ_self (height n+1)) (by decide : 3≠0)
      change (height n+1)^3<(height n+1+1)^3 at next
      exact ⟨grow,by omega⟩
    · rw [height,if_neg grow]
      exact ⟨by omega,by omega⟩

theorem increasing_height (f : Nat → Nat) (inc : Increasing f) :
    ∀n,height (f n)≤height (f (n+1)) := by
  intro n
  let x := height (f n)
  let y := height (f (n+1))
  change x≤y
  by_cases le : x≤y
  · exact le
  · have pow := Nat.pow_le_pow_left (show y+1≤x by omega) 3
    have left : x^3≤f n := (floor_spec _).1
    have right : f (n+1)<(y+1)^3 := (floor_spec _).2
    have step := inc n (n+1) (Nat.lt_succ_self _)
    omega

theorem lower_linear (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) : LowerLinear (fun n => height (f n)) := by
  refine ⟨6,8,fun n => ?_⟩
  let m := n/3
  let y := height (f n)+1
  have div := Nat.mod_add_div n 3
  change n%3+3*m=n at div
  have modlt := Nat.mod_lt n (by decide : 0<3)
  have below := mono inc (i:=3*m) (j:=n) (by omega)
  have count := lower f inc valid m
  have hi : f n<y^3 := (floor_spec _).2
  have algebra : m^3=m*m*m := by grind only
  have two : (2*y)^3=8*y^3 := by grind only
  have cap : m^3≤(2*y)^3 := by rw [algebra,two]; omega
  have ranks := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp cap
  dsimp only [y] at ranks
  change n≤6*height (f n)+8
  omega

private theorem strict_from_steps {s : Nat → Nat} (step : ∀i,s i<s (i+1)) : Increasing s := by
  intro i j lt
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i=j
    · subst i; exact step _
    · exact Nat.lt_trans (ih (by omega)) (step _)

theorem no_minorant (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (L : Nat) :
    ¬Sublinear (fun n => height (f n)-envelope (fun i => height (f i)) L n) := by
  intro lag
  let t := fun n => height (f n)
  obtain ⟨s,inc_s,regular⟩ := regular_subsequence (t:=t) (a:=f) (increasing_height f inc)
    (lower_linear f inc valid) (fun i => (floor_spec _).1) (fun i => (floor_spec _).2) lag
  have order := strict_from_steps inc_s
  have sub (x : Nat) (hx : ∃n,f (s n)=x) : ∃i,f i=x := by obtain ⟨n,h⟩ := hx; exact ⟨s n,h⟩
  have unique : ListTripleBridge.Unique (fun x => ∃n,f (s n)=x) := by
    intro u v hu hv
    exact valid u v (fun x hx => sub x (hu x hx)) (fun x hx => sub x (hv x hx))
  exact no_regular (fun n => f (s n)) (fun i j lt => inc _ _ (order i j lt)) unique (Nat.succ_pos L) regular

/-- Every infinite B₃ sequence has, at all slopes L, macroscopic excess
cube-root growth across arbitrarily late intervals. No cubic cap is assumed. -/
theorem macroscopic (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (L : Nat) :
    ∃q,0<q ∧ ∀N,∃i j,N≤j ∧ i≤j ∧ j<q*(height (f j)-(height (f i)+(j-i)*L)) := by
  let t := fun i => height (f i)
  have neg : ¬∀q,∃C,∀i j,i≤j → q*(t j-(t i+(j-i)*L))≤j+C :=
    fun pos => no_minorant f inc valid L ((sublinear_iff t L).2 pos)
  obtain ⟨q,bad⟩ := Classical.not_forall.mp neg
  have qp : 0<q := by
    by_cases zero : q=0
    · subst q; exact False.elim (bad ⟨0,by intro i j _; simp⟩)
    · omega
  refine ⟨q,qp,fun N => ?_⟩
  have fail : ¬∀i j,i≤j → q*(t j-(t i+(j-i)*L))≤j+q*t N := fun good => bad ⟨q*t N,good⟩
  obtain ⟨i,row⟩ := Classical.not_forall.mp fail
  obtain ⟨j,stop⟩ := Classical.not_forall.mp row
  by_cases ij : i≤j
  · have large : j+q*t N<q*(t j-(t i+(j-i)*L)) := by
      by_cases le : q*(t j-(t i+(j-i)*L))≤j+q*t N
      · exact False.elim (stop (fun _ => le))
      · omega
    have late : N≤j := by
      by_cases low : j≤N
      · have lesser := SlowMinorantRanks.mono (p:=t) (increasing_height f inc) low
        have mult := Nat.mul_le_mul_left q (Nat.le_trans (Nat.sub_le (t j) (t i+(j-i)*L)) lesser)
        omega
      · omega
    refine ⟨i,j,late,ij,?_⟩
    change j<q*(t j-(t i+(j-i)*L))
    omega
  · exact False.elim (stop (fun impossible => False.elim (ij impossible)))

end Erdos41.CubicHeightExcess
#print axioms Erdos41.CubicHeightExcess.no_minorant
#print axioms Erdos41.CubicHeightExcess.macroscopic
