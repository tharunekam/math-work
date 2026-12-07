module
prelude
public import AngularMomentSeparation
public import Init.Data.List.Nat.Sum
public import Init.Data.Int.OfNat

@[expose] public section
namespace Erdos41.FinitePairAngularVariance

def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x::xs => f x+total f xs

def pairTotal {α : Type} (w : α → α → Int) : List α → Int
  | [] => 0
  | x::xs => total (w x) xs+pairTotal w xs

private theorem row {α : Type} (f : α → Int) (xs : List α) (a : Int) :
    total (fun t => (a-f t)^2) xs=(xs.length:Int)*a^2-2*a*total f xs+total (fun t => (f t)^2) xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.length_cons,Int.natCast_succ,ih]
    grind

/-- Exact integral angular variance, including repeated labels in a smoothed bin. -/
theorem identity {α : Type} (f : α → Int) (xs : List α) :
    pairTotal (fun a b => (f a-f b)^2) xs=(xs.length:Int)*total (fun t => (f t)^2) xs-(total f xs)^2 := by
  induction xs with
  | nil => simp [total,pairTotal]
  | cons x xs ih =>
    simp only [pairTotal,row,ih,List.length_cons,Int.natCast_succ,total]
    grind

private theorem sum_mono {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀x∈xs,f x≤g x) : total f xs≤total g xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (h x (.head _)) (ih (fun t ht => h t (.tail _ ht)))

private theorem pairs_mono {α : Type} (xs : List α) (f g : α → α → Int)
    (h : ∀a∈xs,∀b∈xs,f a b≤g a b) : pairTotal f xs≤pairTotal g xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (sum_mono xs _ _ (fun y hy => h x (.head _) y (.tail _ hy)))
      (ih (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)))

def charge (p : Int × Int) := p.1^2+p.2^2

def transverseTicket (d : Nat) (p q : Int × Int) : Int :=
  if d≤(p.1-q.1).natAbs ∧ d≤(p.1-q.2).natAbs then (d^4:Nat) else 0

/-- Every transverse pair comparison in one physical bin spends an explicit
part of the variance of the sum of squared sites. -/
theorem budget (xs : List (Int × Int)) (R h d : Nat)
    (sites : ∀p∈xs,0≤p.1 ∧ 0≤p.2 ∧ p.1≤R ∧ p.2≤R)
    (band : ∀p∈xs,∀q∈xs,(AngularMomentSeparation.sumGap p.1 p.2 q.1 q.2).natAbs≤h)
    (fine : 3*R*h≤d^2) :
    pairTotal (transverseTicket d) xs ≤(xs.length:Int)*total (fun p => (charge p)^2) xs-(total charge xs)^2 := by
  rw [←identity]
  apply pairs_mono
  intro p hp q hq
  obtain ⟨x0,y0,xR,yR⟩ := sites p hp
  obtain ⟨u0,v0,uR,vR⟩ := sites q hq
  unfold transverseTicket
  split
  next away =>
    have lo := AngularMomentSeparation.transverse p.1 p.2 q.1 q.2 R h d x0 y0 u0 v0
      xR yR uR vR (band p hp q hq) away.1 away.2 fine
    have sq := Nat.pow_le_pow_left lo 2
    have conv (z : Int) : ((z.natAbs^2:Nat):Int)=z^2 := by
      rcases Int.le_total 0 z with hz|hz
      · rw [Int.natCast_pow,Int.natAbs_of_nonneg hz]
      · rw [Int.natCast_pow,Int.ofNat_natAbs_of_nonpos hz]; grind
    have cast := Int.ofNat_le.mpr sq
    rw [←Nat.pow_mul,conv] at cast
    change ((d^4:Nat):Int)≤(charge p-charge q)^2
    have eqn : AngularMomentSeparation.squareGap p.1 p.2 q.1 q.2=charge p-charge q := by
      unfold AngularMomentSeparation.squareGap charge
      grind
    rw [←eqn]
    exact cast
  next => exact Int.sq_nonneg _

end Erdos41.FinitePairAngularVariance
#print axioms Erdos41.FinitePairAngularVariance.identity
#print axioms Erdos41.FinitePairAngularVariance.budget
