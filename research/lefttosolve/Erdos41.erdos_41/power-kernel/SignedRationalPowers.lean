module
prelude
public import RationalTermWalk
public import RationalPowerEndpoints

@[expose] public section
namespace Erdos41.SignedRationalPowers
open RationalPowerEndpoints RationalTermWalk RationalGapWalk

structure Atom where
  index : Nat
  plus : Bool
  deriving Repr, DecidableEq

def value (p q D : Nat) (u : Atom) : Int :=
  if u.plus then ((weight p q D u.index : Nat) : Int) else -((weight p q D u.index : Nat) : Int)

def raw (p q D : Nat) (xs : List Atom) := (xs.map (value p q D)).sum

def Clean (f : Atom → Int) (s : Int) : List Atom → Prop
  | [] => True
  | u::us => s+f u≠0 ∧ Clean f (s+f u) us

theorem cut {f : Atom → Int} {xs : List Atom} {s : Int} (h : ¬Clean f s xs) :
    ∃ before after, xs=before++after ∧ s+(before.map f).sum=0 := by
  induction xs generalizing s with
  | nil => exact False.elim (h trivial)
  | cons x xs ih =>
    by_cases stop : s+f x=0
    · exact ⟨[x],xs,rfl,by simpa using stop⟩
    · obtain ⟨front,rest,list,zero⟩ := ih (s:=s+f x) (fun ok => h ⟨stop,ok⟩)
      exact ⟨x::front,rest,by simp [list],by simpa [Int.add_assoc] using zero⟩

def gap (E : Nat) (u : Atom) : Slot := ⟨E-u.index,u.plus⟩

theorem gap_value (p q E : Nat) (u : Atom) (upper : u.index≤E) :
    termValue p q E (gap E u)=value p q E u := by
  have eq : E-(E-u.index)=u.index := by omega
  cases b : u.plus <;> simp [gap,termValue,mass,value,weight,b,eq,Nat.mul_comm]

private theorem gap_sum (p q E : Nat) (xs : List Atom) (upper : ∀ u∈xs, u.index≤E) :
    ((xs.map (gap E)).map (termValue p q E)).sum=raw p q E xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one := gap_value p q E x (upper x (by simp))
    have tail := ih (fun y hy => upper y (List.mem_cons_of_mem x hy))
    simpa only [List.map_cons,List.sum_cons,raw,one] using congrArg (fun n => value p q E x+n) tail

private theorem gap_clean (p q E : Nat) (xs : List Atom) (s : Int)
    (upper : ∀ u∈xs, u.index≤E) (ok : Clean (value p q E) s xs) :
    Avoid p q E s (xs.map (gap E)) := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih =>
    have one := gap_value p q E x (upper x (by simp))
    constructor
    · simpa only [one] using ok.1
    · rw [one]
      exact ih _ (fun y hy => upper y (List.mem_cons_of_mem x hy)) ok.2

theorem clean_bound (p q K : Nat) (first : Atom) (xs : List Atom) (hq : 0<q) (hp : q<p)
    (len : xs.length≤K) (upper : ∀ u∈xs, u.index≤first.index)
    (ord : xs.Pairwise (fun a b => b.index≤a.index))
    (ok : Clean (value p q first.index) (value p q first.index first) xs) :
    p^first.index≤2*p^(cap p q K K 0)*(raw p q first.index (first::xs)).natAbs := by
  let E:=first.index
  let n : Int := if first.plus then 1 else -1
  have init : lifted p n E 0=value p q E first := by
    cases b : first.plus <;> simp [n,E,lifted,value,weight,b]
  have positive : p^(E-0)≤(lifted p n E 0).natAbs := by
    cases b : first.plus <;> simp [n,E,lifted,b]
  have order : (xs.map (gap E)).Pairwise (fun a b => a.gap≤b.gap) := by
    apply List.pairwise_map.mpr
    exact ord.imp (fun {a b} le => Nat.sub_le_sub_left le E)
  have range (u : Slot) (hu : u∈xs.map (gap E)) : 0≤u.gap ∧ u.gap≤E := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨Nat.zero_le _,Nat.sub_le ..⟩
  have path := walk_of_list p q E K 0 n (xs.map (gap E)) (by simpa using len) range order
    (init.symm ▸ gap_clean p q E xs _ upper ok)
  have result := separated hq hp path (Nat.le_refl K) (Nat.zero_le _) positive
  rw [init,gap_sum p q E xs upper] at result
  exact result

/-- Extending the common denominator from E to D only multiplies the
integer numerator by q^(D−E). -/
theorem scale (p q D E : Nat) (xs : List Atom) (ED : E≤D)
    (upper : ∀ x∈xs, x.index≤E) :
    raw p q D xs=((q^(D-E):Nat):Int)*raw p q E xs := by
  induction xs with
  | nil => simp [raw]
  | cons x xs ih =>
    have xe := upper x (by simp)
    have eq : D-x.index=(D-E)+(E-x.index) := by omega
    have pow : q^(D-x.index)=q^(D-E)*q^(E-x.index) :=
      (congrArg (fun n => q^n) eq).trans (Nat.pow_add ..)
    have weightEq : weight p q D x.index=q^(D-E)*weight p q E x.index := by
      simp only [weight,pow]; ac_rfl
    have one : value p q D x=(q^(D-E):Nat)*value p q E x := by
      cases b : x.plus <;> simp [value,b,weightEq,Int.natCast_mul,Int.mul_neg]
    have tail := ih (fun y hy => upper y (List.mem_cons_of_mem x hy))
    change value p q D x+raw p q D xs=((q^(D-E):Nat):Int)*(value p q E x+raw p q E xs)
    rw [one,tail,Int.mul_add]

end Erdos41.SignedRationalPowers
#print axioms Erdos41.SignedRationalPowers.clean_bound
#print axioms Erdos41.SignedRationalPowers.scale
