import Mathlib
import StabilityRank

namespace Rule30TriangleSum
open Rule30TriangleStability

def spanI (f : Int → Int) (a : Int) : Nat → Int
  | 0=>0
  | n+1=>spanI f a n + f (a+(n:Int))

def spanN (f : Int → Nat) (a : Int) : Nat → Nat
  | 0=>0
  | n+1=>spanN f a n + f (a+(n:Int))

def coneI (f : Int → Int) (t : Nat) := spanI f (-(t:Int)) (2*t+1)
def coneN (f : Int → Nat) (t : Nat) := spanN f (-(t:Int)) (2*t+1)

def totalI (f : Nat → Int) : Nat → Int
  | 0=>0
  | n+1=>totalI f n + f n

def totalN (f : Nat → Nat) : Nat → Nat
  | 0=>0
  | n+1=>totalN f n + f n

theorem cast_span (f : Int → Nat) (a : Int) (n : Nat) :
    (spanN f a n:Int)=spanI (fun z=>(f z:Int)) a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [spanN,spanI,Nat.cast_add,ih]

theorem cast_cone (f : Int → Nat) (t : Nat) :
    (coneN f t:Int)=coneI (fun z=>(f z:Int)) t := cast_span _ _ _

private theorem span_bounds (f : Int → Int) (a : Int) (n : Nat) (c : Int)
    (range : ∀z, 0≤f z ∧ f z≤c) : 0≤ spanI f a n ∧ spanI f a n≤c*(n:Int) := by
  induction n with
  | zero => simp [spanI]
  | succ n ih =>
    have one:=range (a+(n:Int))
    change 0≤ spanI f a n+f (a+(n:Int)) ∧ spanI f a n+f (a+(n:Int))≤c*((n+1:Nat):Int)
    rw [show c*((n+1:Nat):Int)=c*(n:Int)+c by push_cast; ring]
    omega

private theorem extend (f : Int → Int) (a : Int) (n : Nat) :
    spanI f (a-1) (n+1)=f (a-1)+spanI f a n := by
  induction n with
  | zero => simp [spanI]
  | succ n ih =>
    change spanI f (a-1) (n+1)+f (a-1+((n+1:Nat):Int))=f (a-1)+(spanI f a n+f (a+(n:Int)))
    rw [ih,show a-1+((n+1:Nat):Int)=a+(n:Int) by omega]
    omega

private theorem cone_expand (f : Int → Int) (nonneg : ∀z,0≤f z) (t : Nat) :
    coneI f t≤coneI f (t+1) := by
  let a:= -(t:Int)
  let n:=2*t+1
  have e : coneI f (t+1)=spanI f (a-1) ((n+1)+1) := by
    unfold coneI
    rw [show -((t+1:Nat):Int)=a-1 by dsimp [a]; omega,
      show 2*(t+1)+1=(n+1)+1 by dsimp [n]; omega]
  have l:=nonneg (a-1)
  have r:=nonneg (a+(n:Int))
  rw [e,extend]
  change spanI f a n≤f (a-1)+(spanI f a n+f (a+(n:Int)))
  omega

theorem nat_split (f : Int → Nat) (a : Int) (k n : Nat) :
    spanN f a (k+n)=spanN f a k+spanN f (a+(k:Int)) n := by
  induction n with
  | zero => simp [spanN]
  | succ n ih =>
    change spanN f a (k+n)+f (a+((k+n:Nat):Int))=spanN f a k+
      (spanN f (a+(k:Int)) n+f (a+(k:Int)+(n:Int)))
    rw [ih,show a+((k+n:Nat):Int)=a+(k:Int)+(n:Int) by omega]
    omega

private theorem shift_budget (f : Int → Nat) (bound : ∀z,f z≤1) (a : Int) (n j : Nat) :
    spanN f (a+(j:Int)) n≤ spanN f a n+j := by
  have cap : ∀k,spanN f (a+(n:Int)) k≤k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have b:=bound (a+(n:Int)+(k:Int))
      change spanN f (a+(n:Int)) k+f (a+(n:Int)+(k:Int))≤k+1
      omega
  have a1:=nat_split f a j n
  have a2:=nat_split f a n j
  rw [Nat.add_comm j n] at a1
  have b:=cap j
  omega

private theorem strip_budget (f : Int → Bool) (a : Int) (n : Nat) :
    spanN (FourStrip.stripe f) a n ≤ 4*spanN (fun z=>FourStrip.white (f z)) a n+6 := by
  let w:=fun z=>FourStrip.white (f z)
  have bnd (z : Int) : w z≤1 := by
    cases h : f z <;> simp [w,FourStrip.white,h]
  have split : spanN (FourStrip.stripe f) a n=
      spanN w a n+spanN w (a+1) n+spanN w (a+2) n+spanN w (a+3) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [spanN]
      rw [ih]
      change _+(w (a+(n:Int))+w (a+(n:Int)+1)+w (a+(n:Int)+2)+w (a+(n:Int)+3))=_
      rw [show a+(n:Int)+1=a+1+(n:Int) by omega,
        show a+(n:Int)+2=a+2+(n:Int) by omega,
        show a+(n:Int)+3=a+3+(n:Int) by omega]
      omega
  have s1:=shift_budget w bnd a n 1
  have s2:=shift_budget w bnd a n 2
  have s3:=shift_budget w bnd a n 3
  change spanN w (a+1) n≤ spanN w a n+1 at s1
  change spanN w (a+2) n≤ spanN w a n+2 at s2
  change spanN w (a+3) n≤ spanN w a n+3 at s3
  change spanN (FourStrip.stripe f) a n≤4*spanN w a n+6
  omega

def massRow (x : Nat → Int → Bool) (t : Nat) := coneN (fun z=>FourStrip.white (x t z)) t
def badRow (x : Nat → Int → Bool) (t : Nat) := coneN (rowBad (x t)) t
def mass (x : Nat → Int → Bool) := totalN (massRow x)
def defects (x : Nat → Int → Bool) := totalN (badRow x)
def slackRow (x : Nat → Int → Bool) (t : Nat) := coneI (rowSlack (x t)) t
def potentialRow (x : Nat → Int → Bool) (t : Nat) := coneN (rowPotential (x t)) t

private theorem slack_row_range (x : Nat → Int → Bool) (t : Nat) :
    0≤ slackRow x t ∧ slackRow x t≤9*(2*(t:Int)+1) := by
  have b:=span_bounds (rowSlack (x t)) (-(t:Int)) (2*t+1) 9
    (fun z=>slack_range _ _ _ _ _)
  change 0≤ slackRow x t ∧ slackRow x t≤9*((2*t+1:Nat):Int) at b
  omega

private theorem pot_cap (x : Nat → Int → Bool) (t : Nat) :
    (potentialRow x t:Int)≤6*(2*(t:Int)+1) := by
  have lim (z : Int) : 0≤(rowPotential (x t) z:Int) ∧ (rowPotential (x t) z:Int)≤6 := by
    have h : rowPotential (x t) z≤6 := potential_cap _ _ _
    omega
  have b := (span_bounds (fun z=>(rowPotential (x t) z:Int)) (-(t:Int)) (2*t+1) 6 lim).2
  change coneI (fun z=>(rowPotential (x t) z:Int)) t≤6*((2*t+1:Nat):Int) at b
  rw [←cast_cone] at b
  change (potentialRow x t:Int)≤6*((2*t+1:Nat):Int) at b
  omega

private theorem span_slack (x : Nat → Int → Bool)
    (law : ∀t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) (a : Int) (n : Nat) :
    spanI (rowSlack (x t)) a n =
      (spanN (rowPotential (x (t+1))) a n:Int)-(spanN (rowPotential (x t)) a n:Int)+
      4*(spanN (FourStrip.stripe (x t)) a n:Int)-
      (spanN (fun z=>FourStrip.white (x t z)) a n:Int)-6*(n:Int) := by
  induction n with
  | zero => simp [spanI,spanN]
  | succ n ih =>
    have e:=rowSlack_coboundary x law t (a+(n:Int))
    simp only [spanI,spanN,Nat.cast_add]
    omega

theorem slack_row_le (x : Nat → Int → Bool)
    (law : ∀t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) : slackRow x t≤(potentialRow x (t+1):Int)-(potentialRow x t:Int)+
      15*(massRow x t:Int)-6*(2*(t:Int)+1)+24 := by
  have s:=span_slack x law t (-(t:Int)) (2*t+1)
  change slackRow x t=(coneN (rowPotential (x (t+1))) t:Int)-(potentialRow x t:Int)+
      4*(coneN (FourStrip.stripe (x t)) t:Int)-(massRow x t:Int)-6*((2*t+1:Nat):Int) at s
  have expand:=cone_expand (fun z=>(rowPotential (x (t+1)) z:Int)) (fun _=>by omega) t
  simp only [←cast_cone] at expand
  change (coneN (rowPotential (x (t+1))) t:Int)≤(potentialRow x (t+1):Int) at expand
  have medium:=strip_budget (x t) (-(t:Int)) (2*t+1)
  change coneN (FourStrip.stripe (x t)) t≤4*massRow x t+6 at medium
  omega

private theorem span_charge (x : Nat → Int → Bool)
    (law : ∀t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) (a : Int) (n : Nat) :
    4*(spanN (rowBad (x t)) a n:Int)+(rowRank (x t) a:Int) ≤
      5*(spanI (rowSlack (x t)) a n+spanI (rowSlack (x (t+1))) a n)+(rowRank (x t) (a+(n:Int)):Int) := by
  induction n with
  | zero => simp [spanN,spanI]
  | succ n ih =>
    have e:=row_charge x law t (a+(n:Int))
    simp only [spanN,spanI,Nat.cast_add]
    rw [show a+((n:Int)+((1:Nat):Int))=a+(n:Int)+1 by omega]
    omega

theorem bad_row_le (x : Nat → Int → Bool)
    (law : ∀t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) : 4*(badRow x t:Int)≤5*(slackRow x t+slackRow x (t+1))+14 := by
  have z:=span_charge x law t (-(t:Int)) (2*t+1)
  change 4*(badRow x t:Int)+(rowRank (x t) (-(t:Int)):Int)≤
    5*(slackRow x t+coneI (rowSlack (x (t+1))) t)+_ at z
  have expand:=cone_expand (rowSlack (x (t+1))) (fun _=>(slack_range _ _ _ _ _).1) t
  change coneI (rowSlack (x (t+1))) t≤ slackRow x (t+1) at expand
  have cap : rowRank (x t) (-(t:Int)+((2*t+1:Nat):Int))≤14:=rank_cap _ _ _ _ _ _
  omega

theorem slack_total (x : Nat → Int → Bool)
    (law : ∀t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (N : Nat) : totalI (slackRow x) N ≤ 15*(mass x N:Int)-6*(N:Int)^2+36*(N:Int)+6 := by
  have aux (n : Nat) : totalI (slackRow x) n≤(potentialRow x n:Int)+
      15*(mass x n:Int)-6*(n:Int)^2+24*(n:Int) := by
    induction n with
    | zero => simp [totalI,mass,totalN]
    | succ n ih =>
      have z:=slack_row_le x law n
      have eq : (n.succ:Int)^2=(n:Int)^2+2*(n:Int)+1 := by push_cast; ring
      change totalI (slackRow x) n+slackRow x n ≤ (potentialRow x (n+1):Int)+
        15*((mass x n+massRow x n:Nat):Int)-6*(n.succ:Int)^2+24*(n.succ:Int)
      rw [Nat.cast_add,eq]
      omega
  have a:=aux N
  have p:=pot_cap x N
  omega

theorem triangle_charge (x : Nat → Int → Bool)
    (law : ∀t z, x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (N : Nat) : 4*(defects x N:Int)≤
      30*(5*(mass x N:Int)-2*(N:Int)^2)+464*(N:Int)+105 := by
  have aux (n : Nat) : 4*(defects x n:Int)+5*slackRow x 0≤
      10*totalI (slackRow x) n+5*slackRow x n+14*(n:Int) := by
    induction n with
    | zero => simp [defects,totalN,totalI]
    | succ n ih =>
      have z:=bad_row_le x law n
      change 4*((defects x n+badRow x n:Nat):Int)+5*slackRow x 0≤
        10*(totalI (slackRow x) n+slackRow x n)+5*slackRow x (n+1)+14*(n.succ:Int)
      rw [Nat.cast_add]
      omega
  have a:=aux N
  have b:=slack_total x law N
  have c:=(slack_row_range x 0).1
  have d:=(slack_row_range x N).2
  omega

end Rule30TriangleSum
#print axioms Rule30TriangleSum.slack_row_le
#print axioms Rule30TriangleSum.bad_row_le

#print axioms Rule30TriangleSum.slack_total
#print axioms Rule30TriangleSum.triangle_charge
