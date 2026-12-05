import PrefixSemantics
import Std.Sat.CNF

namespace Green17Prefix138
open Green17Prefix204
open Std.Sat

structure LocalModel (f : Nat → Bool) : Prop where
  free : ∀ a d, 0 < d → a+2*d < 138 → f a = true → f (a+d) = true → f (a+2*d) = true → False
  hit : ∀ a d, 0 < d → a+16*d < 138 → ∃ t : Nat, t < 17 ∧ f (a+t*d) = true
  small : count f 0 138 ≤ 10
  density : ∀ s w b : Nat, (w,b) ∈ [(17,1),(34,2),(51,3),(68,4),(73,5),(85,6),(102,8)] →
    s+w≤138 → b≤count f s w

def redId (i : Nat) := 2*i
def prefixId (i k : Nat) := 2*(12*i+k)+1

def assignment (f : Nat → Bool) (id : Nat) : Bool :=
  if id%2=0 then f (id/2) else threshold f ((id/2)/12) ((id/2)%12)

@[simp] theorem red_value (f : Nat → Bool) (i : Nat) : assignment f (redId i) = f i := by
  unfold assignment redId
  have a : (2*i)%2=0 := by omega
  have b : (2*i)/2=i := by omega
  simp [a,b]

@[simp] theorem prefix_value (f : Nat → Bool) (i k : Nat) (hk : k<12) :
    assignment f (prefixId i k) = threshold f i k := by
  unfold assignment prefixId
  have q : (2*(12*i+k)+1)/2=12*i+k := by omega
  have r : (12*i+k)/12=i := by omega
  have t : (12*i+k)%12=k := by omega
  simp [q,r,t]

theorem count_at (f : Nat → Bool) (s n j : Nat) (lt : j<n) (red : f (s+j)=true) :
    1 ≤ count f s n := by
  have e : n = (j+1)+(n-(j+1)) := by omega
  rw [e,count_join]
  have bit : 1 ≤ count f s (j+1) := by simp [count,red]
  omega

structure CheckedClause where
  clause : CNF.Clause Nat
  sound : ∀ f : Nat → Bool, LocalModel f → clause.eval (assignment f) = true

def redClause (a d : Nat) (pos : 0<d) (lim : a+2*d<138) : CheckedClause :=
  ⟨[(redId a,false),(redId (a+d),false),(redId (a+2*d),false)],by
    intro f model
    have no := model.free a d pos lim
    simp only [CNF.Clause.eval_cons,red_value,CNF.Clause.eval_nil,Bool.or_false]
    cases ha : f a <;> cases hb : f (a+d) <;> cases hc : f (a+2*d) <;> simp_all⟩

def blueClause (a d : Nat) (pos : 0<d) (lim : a+16*d<138) : CheckedClause :=
  ⟨(List.range 17).map (fun t => (redId (a+t*d),true)),by
    intro f model
    obtain ⟨t,ht,h⟩ := model.hit a d pos lim
    apply List.any_eq_true.mpr
    refine ⟨(redId (a+t*d),true),List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩,?_⟩
    simp [h]⟩

def zeroClause (i : Nat) : CheckedClause :=
  ⟨[(prefixId i 0,true)],by intro f _;simp [CNF.Clause.eval,threshold]⟩

def rangeClause (i k : Nat) (small : i<k) (hk : k<12) : CheckedClause :=
  ⟨[(prefixId i k,false)],by
    intro f _
    have lo := length_bound f 0 i
    simp [CNF.Clause.eval,hk,threshold,show ¬ k ≤ count f 0 i by omega]⟩

def monotoneClause (i k : Nat) (hk : k<11) : CheckedClause :=
  ⟨[(prefixId i (k+1),false),(prefixId i k,true)],by
    intro f _
    have a : k<12 := by omega
    have b : k+1<12 := by omega
    simp [CNF.Clause.eval,a,b,threshold] <;> omega⟩

def capClause : CheckedClause :=
  ⟨[(prefixId 138 11,false)],by
    intro f m
    simp [CNF.Clause.eval,threshold,show ¬ 11 ≤ count f 0 138 by have := m.small; omega]⟩

def regionClause (s w b k : Nat) (rule : (w,b) ∈ [(17,1),(34,2),(51,3),(68,4),(73,5),(85,6),(102,8)] )
    (inside : s+w≤138) (slot : k<11) : CheckedClause :=
  ⟨[(prefixId s k,false),(prefixId (s+w) (min (k+b) 11),true)],by
    intro f model
    have bound := model.density s w b rule inside
    have split := count_join f 0 s w
    have lo : k<12 := by omega
    have hi : min (k+b) 11<12 := by omega
    simp only [Nat.zero_add] at split
    simp [CNF.Clause.eval,lo,hi,threshold] <;> omega⟩

#print axioms regionClause
end Green17Prefix138
