module
prelude
public import FivePacking
public import FiveSound
public import FiveCosts
@[expose] public section
namespace Erdos28.FiveRows
open Erdos28.FivePacking

noncomputable def unpack (n : Nat) : Five Nat :=
  ⟨n%536870912,(n>>>29)%536870912,(n>>>58)%536870912,(n>>>87)%536870912,(n>>>116)%536870912⟩
noncomputable def feature (a : Nat) : Five Nat := unpack (atRow a).p
noncomputable def coherent (r : Row) : Bool :=
  let f := unpack r.p
  decide (f.a≤8191 ∧ f.b≤8191 ∧ f.c≤8191 ∧ f.d≤8191 ∧ f.e≤8191 ∧
    P f=r.p ∧ Q f=r.q ∧ 4096*sum f=r.csum)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem coherentAll : entries.all coherent = true := by decide

set_option maxRecDepth 60000 in
private theorem row_parts (a : Nat) (ha : a<329) :
    bounded (feature a) ∧ P (feature a)=(atRow a).p ∧ Q (feature a)=(atRow a).q ∧
    4096*sum (feature a)=(atRow a).csum := by
  have len : entries.length=329 := by rfl
  have ha' : a<entries.length := by omega
  have eq : atRow a = entries[a] := by simp only [atRow,List.getElem?_eq_getElem ha',Option.getD_some]
  have mem : atRow a ∈ entries := by
    rw [eq]
    exact List.getElem_mem ha'
  have u := List.all_eq_true.mp coherentAll (atRow a) mem
  unfold coherent at u
  obtain ⟨h1,h2,h3,h4,h5,hp,hq,hs⟩ := of_decide_eq_true u
  exact ⟨⟨h1,h2,h3,h4,h5⟩,hp,hq,hs⟩

theorem actual_pair_of_valid (a b : Nat) (ha : a<329) (hb : b≤a) (ok : validRow a=true) :
    centeredDot (feature a) (feature b) ≤ weight (a-b) - 10474637 - phase (a+b) + 5926 := by
  have ⟨ha0,hap,_,has⟩ := row_parts a ha
  have ⟨hb0,_,hbq,hbs⟩ := row_parts b (by omega)
  have u := packed_pair a b ha hb ok
  have t := centered_dot (feature a) (feature b) ha0 hb0
  rw [hap,hbq] at t
  have de : ((atRow a).p*(atRow b).q/B^4)%B = digit (atRow a).p (atRow b).q := by
    unfold digit
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  rw [de] at t
  change ((digit (atRow a).p (atRow b).q) + (phaseStream (a+b)%33554432) + 94354791 ≤
    (weightStream (a-b)%33554432) + (atRow a).csum + (atRow b).csum + 16777216) at u
  unfold weight phase
  change centeredDot (feature a) (feature b) =
    (digit (atRow a).p (atRow b).q : Int) -
    4096*((sum (feature a) : Int)+(sum (feature b) : Int)) + 83886080 at t
  omega

#print axioms actual_pair_of_valid
end Erdos28.FiveRows
