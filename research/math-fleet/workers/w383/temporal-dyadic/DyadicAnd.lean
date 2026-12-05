import Init

namespace Rule30DyadicAnd

abbrev Orbit := Nat → Int → Bool
def Law (x : Orbit) := ∀t i, x (t+1) i=(x t (i-1) ^^ (x t i || x t (i+1)))
def Seed (x : Orbit) := ∀i, x 0 i=decide (i=0)

def lin (a b c : Bool) := a ^^ (b ^^ c)

/-- The base source is exactly the adjacent black pair, and all larger
dyadic defects are computed by four smaller motif parities. -/
def gate (x : Orbit) : Nat → Nat → Int → Bool
  | 0,t,i => x t i && x t (i+1)
  | k+1,t,i =>
    let n : Nat := 2^k
    gate x k (t+n) i ^^ (gate x k t (i-(n:Int)) ^^
      (gate x k t i ^^ gate x k t (i+(n:Int))))

private theorem one (a b c : Bool) :
    (a ^^ (b || c)) = (lin a b c ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem compose (a b c d e h l m r : Bool) :
    (lin (lin a b c ^^ l) (lin b c d ^^ m) (lin c d e ^^ r) ^^ h) =
      (lin a c e ^^ (h ^^ (l ^^ (m ^^ r)))) := by
  revert a b c d e h l m r
  decide +kernel

/-- The nonlinear correction to the three-site Rule 150 contribution
over an arbitrary dyadic time step, at every physical site. -/
theorem cone (x : Orbit) (law : Law x) (k t : Nat) (i : Int) :
    x (t+2^k) i =
      (lin (x t (i-((2^k:Nat):Int))) (x t i) (x t (i+((2^k:Nat):Int))) ^^
        gate x k t i) := by
  induction k generalizing t i with
  | zero => simpa [gate] using (law t i).trans (one _ _ _)
  | succ k ih =>
    let n : Nat:=2^k
    have power : 2^(k+1)=n+n := by dsimp [n]; rw [Nat.pow_succ,Nat.mul_two]
    have outer:=ih (t+n) i
    have left:=ih t (i-(n:Int))
    have center:=ih t i
    have right:=ih t (i+(n:Int))
    change x (t+n+n) i = _ at outer
    change x (t+n) (i-(n:Int)) = _ at left
    change x (t+n) i = _ at center
    change x (t+n) (i+(n:Int)) = _ at right
    rw [power,show t+(n+n)=t+n+n by omega,outer]
    change (lin (x (t+n) (i-(n:Int))) (x (t+n) i) (x (t+n) (i+(n:Int))) ^^
      gate x k (t+n) i) = _
    rw [left,center,right]
    change (lin
      (lin (x t (i-(n:Int)-(n:Int))) (x t (i-(n:Int))) (x t (i-(n:Int)+(n:Int))) ^^
        gate x k t (i-(n:Int)))
      (lin (x t (i-(n:Int))) (x t i) (x t (i+(n:Int))) ^^ gate x k t i)
      (lin (x t (i+(n:Int)-(n:Int))) (x t (i+(n:Int))) (x t (i+(n:Int)+(n:Int))) ^^
        gate x k t (i+(n:Int))) ^^ gate x k (t+n) i) = _
    rw [show i-(n:Int)-(n:Int)=i-((n+n:Nat):Int) by omega,
      show i+(n:Int)+(n:Int)=i+((n+n:Nat):Int) by omega,
      show i-(n:Int)+(n:Int)=i by omega,show i+(n:Int)-(n:Int)=i by omega]
    exact compose _ _ _ _ _ _ _ _ _

theorem exterior (x : Orbit) (initial : Seed x) (law : Law x) (t : Nat) (i : Int)
    (h : i< -(t:Int) ∨ (t:Int)<i) : x t i=false := by
  induction t generalizing i with
  | zero =>
    have ne : i≠0 := by omega
    simp [initial i,ne]
  | succ t ih =>
    rw [law t i,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
    rfl

theorem center_half (x : Orbit) (initial : Seed x) (law : Law x)
    (k t : Nat) (inside : t<2^k) :
    x (t+2^k) 0=(x t 0 ^^ gate x k t 0) := by
  have e:=cone x law k t 0
  have a:=exterior x initial law t (0-((2^k:Nat):Int)) (Or.inl (by omega))
  have b:=exterior x initial law t (0+((2^k:Nat):Int)) (Or.inr (by omega))
  rw [a,b] at e
  simpa [lin] using e

def sign : Bool → Int | false => -1 | true => 1
def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum f n+f n

theorem signed_half_block (x : Orbit) (initial : Seed x) (law : Law x)
    (k r : Nat) (inside : r≤2^k) :
    sum (fun i=> sign (x i 0)) (2^k+r) =
      sum (fun i=>sign (x i 0)) (2^k) +
        sum (fun i=>if gate x k i 0 then -sign (x i 0) else sign (x i 0)) r := by
  induction r with
  | zero => simp [sum]
  | succ r ih =>
    have h:=center_half x initial law k r (by omega)
    rw [Nat.add_comm r (2^k)] at h
    have weight : sign (x (2^k+r) 0) =
        (if gate x k r 0 then -sign (x r 0) else sign (x r 0)) := by
      rw [h]
      cases a : x r 0 <;> cases b : gate x k r 0 <;> decide
    change sum (fun i=>sign (x i 0)) (2^k+r)+sign (x (2^k+r) 0)=_
    rw [ih (by omega),weight]
    change _=_+(_+_)
    omega

end Rule30DyadicAnd
#print axioms Rule30DyadicAnd.cone
#print axioms Rule30DyadicAnd.exterior
#print axioms Rule30DyadicAnd.center_half
#print axioms Rule30DyadicAnd.signed_half_block
