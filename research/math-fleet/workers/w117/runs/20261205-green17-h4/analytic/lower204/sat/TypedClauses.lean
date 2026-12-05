import PrefixSemantics
import Std.Sat.CNF

namespace Green17Prefix204
open Std.Sat

structure LocalModel (f : Nat → Bool) : Prop where
  free : ∀ a d, 0 < d → a+2*d < 204 → f a = true → f (a+d) = true → f (a+2*d) = true → False
  hit : ∀ a d, 0 < d → a+16*d < 204 → ∃ t : Nat, t < 17 ∧ f (a+t*d) = true
  small : count f 0 204 ≤ 16

def redId (i : Nat) := 2*i
def prefixId (i k : Nat) := 2*(18*i+k)+1

def assignment (f : Nat → Bool) (id : Nat) : Bool :=
  if id%2=0 then f (id/2) else threshold f ((id/2)/18) ((id/2)%18)

@[simp] theorem red_value (f : Nat → Bool) (i : Nat) : assignment f (redId i) = f i := by
  unfold assignment redId
  have a : (2*i)%2=0 := by omega
  have b : (2*i)/2=i := by omega
  simp [a,b]

@[simp] theorem prefix_value (f : Nat → Bool) (i k : Nat) (hk : k<18) :
    assignment f (prefixId i k) = threshold f i k := by
  unfold assignment prefixId
  have p : (2*(18*i+k)+1)%2≠0 := by omega
  have q : (2*(18*i+k)+1)/2=18*i+k := by omega
  have r : (18*i+k)/18=i := by omega
  have t : (18*i+k)%18=k := by omega
  simp [p,q,r,t]

theorem count_at (f : Nat → Bool) (s n j : Nat) (lt : j<n) (red : f (s+j)=true) :
    1 ≤ count f s n := by
  have e : n = (j+1)+(n-(j+1)) := by omega
  rw [e,count_join]
  have bit : 1 ≤ count f s (j+1) := by simp [count,red]
  omega

structure CheckedClause where
  clause : CNF.Clause Nat
  sound : ∀ f : Nat → Bool, LocalModel f → clause.eval (assignment f) = true

def redClause (a d : Nat) (pos : 0<d) (lim : a+2*d<204) : CheckedClause :=
  ⟨[(redId a,false),(redId (a+d),false),(redId (a+2*d),false)],by
    intro f model
    have no := model.free a d pos lim
    simp only [CNF.Clause.eval_cons,red_value,CNF.Clause.eval_nil,Bool.or_false]
    cases ha : f a <;> cases hb : f (a+d) <;> cases hc : f (a+2*d) <;> simp_all⟩

def blueClause (a d : Nat) (pos : 0<d) (lim : a+16*d<204) : CheckedClause :=
  ⟨(List.range 17).map (fun t => (redId (a+t*d),true)),by
    intro f model
    obtain ⟨t,ht,h⟩ := model.hit a d pos lim
    apply List.any_eq_true.mpr
    refine ⟨(redId (a+t*d),true),List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩,?_⟩
    simp [h]⟩

def zeroClause (i : Nat) : CheckedClause :=
  ⟨[(prefixId i 0,true)],by intro f _;simp [CNF.Clause.eval,threshold]⟩

def rangeClause (i k : Nat) (small : i<k) (hk : k<18) : CheckedClause :=
  ⟨[(prefixId i k,false)],by
    intro f _
    have lo := length_bound f 0 i
    simp [CNF.Clause.eval,hk,threshold,show ¬ k ≤ count f 0 i by omega]⟩

def monotoneClause (i k : Nat) (hk : k<17) : CheckedClause :=
  ⟨[(prefixId i (k+1),false),(prefixId i k,true)],by
    intro f _
    have a : k<18 := by omega
    have b : k+1<18 := by omega
    simp [CNF.Clause.eval,a,b,threshold] <;> omega⟩

def capClause : CheckedClause :=
  ⟨[(prefixId 204 17,false)],by
    intro f m
    simp [CNF.Clause.eval,threshold,show ¬ 17 ≤ count f 0 204 by have := m.small; omega]⟩

def rowCountClause (s k : Nat) (hs : s+16<204) (hk : k<17) : CheckedClause :=
  ⟨[(prefixId s k,false),(prefixId (s+17) (k+1),true)],by
    intro f model
    obtain ⟨j,jt,jr⟩ := model.hit s 1 (by decide) (by simpa using hs)
    have bound := count_at f s 17 j jt (by simpa using jr)
    have lower := count_join f 0 s 17
    have a : k<18 := by omega
    have b : k+1<18 := by omega
    simp [CNF.Clause.eval,a,b,threshold] <;> simp only [Nat.zero_add] at lower <;> omega⟩

#print axioms redClause
#print axioms rowCountClause
end Green17Prefix204
