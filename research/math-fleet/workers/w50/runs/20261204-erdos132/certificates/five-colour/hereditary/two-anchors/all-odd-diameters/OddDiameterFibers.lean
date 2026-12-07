import OddDiameterChains
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace Erdos132.OddDiameterFibers
open OddDiameterChords OddDiameterChains

structure Cycle (m : Nat) (p : ℤ → Point) (R : ℝ) : Prop where
  period : ∀ c, p (c+(2*(m:ℤ)+1))=p c
  edge : ∀ c, sq (p c) (p (c+1))=R
  disjoint_edges : ∀ (c k : ℤ), 2≤k → k≤2*(m:ℤ)-1 →
    orient (p c) (p (c+1)) (p (c+k))*orient (p c) (p (c+1)) (p (c+k+1))<0

private theorem swap_base (a b x : Point) : orient b a x = -orient a b x := by
  simp only [orient,det,Prod.fst_sub,Prod.snd_sub]; ring

private theorem symmetric (a b : Point) : sq a b=sq b a := by
  simp only [sq,q,Prod.fst_sub,Prod.snd_sub]; ring

private theorem subtracted (a b c : Point) : sq (a-c) (b-c)=sq a b := by
  simp only [sq,q,Prod.fst_sub,Prod.snd_sub]; ring

theorem bisectors {m : Nat} (hm : 2≤m) {p : ℤ → Point} {R : ℝ} (C : Cycle m p R)
    (c : ℤ) (k : Nat) (lo : 2≤k) (hi : k≤2*m-1) :
    if k%2=0 then sq (p (c+k)) (p (c-1))<sq (p (c+k)) (p (c+1))
    else sq (p (c+k)) (p (c+1))<sq (p (c+k)) (p (c-1)) := by
  let a := p (c-1)
  let b := p (c+1)
  let o := p c
  let x := fun i : Nat => p (c+2+i)-o
  let r := 2*m-2
  have left (t : ℤ) (t0 : 1≤t) (t1 : t≤2*(m:ℤ)-2) :
      orient o a (p (c+t))*orient o a (p (c+t+1))<0 := by
    have h := C.disjoint_edges (c-1) (t+1) (by omega) (by omega)
    rw [show c-1+1=c by omega,show c-1+(t+1)=c+t by omega] at h
    dsimp [o,a]
    rw [swap_base (p (c-1)) (p c) (p (c+t)),swap_base (p (c-1)) (p c) (p (c+t+1))]
    simpa only [neg_mul_neg] using h
  have right (t : ℤ) (t0 : 2≤t) (t1 : t≤2*(m:ℤ)-1) :
      orient o b (p (c+t))*orient o b (p (c+t+1))<0 := C.disjoint_edges c t t0 t1
  have bal : q (a-o)=q (b-o) := by
    change sq (p (c-1)) (p c)=sq (p (c+1)) (p c)
    rw [symmetric (p (c+1)) (p c),C.edge c,←C.edge (c-1),show c-1+1=c by omega]
  have front : det (a-o) (b-o)*det (a-o) (x 0)<0 := by
    have h := left 1 (by decide) (by omega)
    change orient o a b*orient o a (p (c+2+(0:Nat)))<0
    simpa only [b,Nat.cast_zero,add_zero,show c+1+1=c+2 by omega] using h
  have back : det (b-o) (x (r-1))*det (b-o) (a-o)<0 := by
    have h := right (2*(m:ℤ)-1) (by omega) (by omega)
    have last : c+(2*(m:ℤ)-1)+1=(c-1)+(2*(m:ℤ)+1) := by ring
    rw [last,C.period] at h
    change orient o b (p (c+2+((r-1:Nat):ℤ)))*orient o b a<0
    simpa only [show c+2+((r-1:Nat):ℤ)=c+(2*(m:ℤ)-1) by dsimp [r]; omega] using h
  have sa (i : Nat) (h : i+1<r) : det (a-o) (x i)*det (a-o) (x (i+1))<0 := by
    have s := left (2+(i:ℤ)) (by omega) (by dsimp [r] at h; omega)
    change orient o a (p (c+2+i))*orient o a (p (c+2+((i+1:Nat):ℤ)))<0
    simpa [Nat.cast_add,add_assoc] using s
  have sb (i : Nat) (h : i+1<r) : det (b-o) (x i)*det (b-o) (x (i+1))<0 := by
    have s := right (2+(i:ℤ)) (by omega) (by dsimp [r] at h; omega)
    change orient o b (p (c+2+i))*orient o b (p (c+2+((i+1:Nat):ℤ)))<0
    simpa [Nat.cast_add,add_assoc] using s
  have z := alternating_bisectors (a-o) (b-o) x r (by dsimp [r]; omega) bal front back sa sb
    (k-2) (by dsimp [r]; omega)
  have idx : c+2+((k-2:Nat):ℤ)=c+k := by omega
  have parity : (k-2)%2=k%2 := by omega
  simpa only [x,idx,parity,subtracted,a,b] using z

def position (c : ℤ) (forward : Bool) (t : Nat) : ℤ :=
  if forward then c+2*(t:ℤ) else c-2*(t:ℤ)

theorem next_radius {m : Nat} (hm : 2≤m) {p : ℤ → Point} {R : ℝ} (C : Cycle m p R)
    (c : ℤ) (f : Bool) (t : Nat) (lo : 1≤t) (hi : t<m) :
    sq (p c) (p (position c f t)) < sq (p c) (p (position c f (t+1))) := by
  cases f with
  | true =>
    let a := c+2*(t:ℤ)+1
    let k := 2*(m-t)
    have h := bisectors hm C a k (by dsimp [k]; omega) (by dsimp [k]; omega)
    rw [if_pos (by dsimp [k]; omega : k%2=0)] at h
    have et : a+k=c+(2*(m:ℤ)+1) := by dsimp [a,k]; omega
    rw [et,C.period] at h
    change sq (p c) (p (c+2*(t:ℤ)))<sq (p c) (p (c+2*((t+1:Nat):ℤ)))
    simpa only [show a-1=c+2*(t:ℤ) by dsimp [a]; omega,
      show a+1=c+2*((t+1:Nat):ℤ) by dsimp [a]; omega] using h
  | false =>
    let a := c-(2*(t:ℤ)+1)
    let k := 2*t+1
    have h := bisectors hm C a k (by dsimp [k]; omega) (by dsimp [k]; omega)
    rw [if_neg (by dsimp [k]; omega : ¬k%2=0)] at h
    have et : a+k=c := by dsimp [a,k]; omega
    rw [et] at h
    change sq (p c) (p (c-2*(t:ℤ)))<sq (p c) (p (c-2*((t+1:Nat):ℤ)))
    simpa only [show a+1=c-2*(t:ℤ) by dsimp [a]; omega,
      show a-1=c-2*((t+1:Nat):ℤ) by dsimp [a]; omega] using h

theorem strict_rows {m : Nat} (hm : 2≤m) {p : ℤ → Point} {R : ℝ} (C : Cycle m p R)
    (c : ℤ) (s : Bool) : StrictMono (fun i : Fin m => sq (p c) (p (position c s (i.val+1)))) := by
  cases m with
  | zero => omega
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact next_radius hm C c s (i.val+1) (by omega) (by omega)

def offset (m : Nat) (s : Bool) (t : Nat) : Nat := if s then 2*t else 2*m+1-2*t

private theorem covered {m : Nat} (k : Fin (2*m)) :
    ∃ s : Bool, ∃ j : Fin m, k.val+1=offset m s (j.val+1) := by
  by_cases even : (k.val+1)%2=0
  · refine ⟨true,⟨(k.val+1)/2-1,by omega⟩,?_⟩
    dsimp [offset]; omega
  · refine ⟨false,⟨(2*m-k.val)/2-1,by omega⟩,?_⟩
    dsimp [offset]; omega

private theorem agrees {m : Nat} {p : ℤ → Point} {R : ℝ} (C : Cycle m p R)
    (c : ℤ) (s : Bool) (j : Fin m) :
    p (c+(offset m s (j.val+1):ℤ))=p (position c s (j.val+1)) := by
  cases s with
  | true => dsimp [offset,position]; congr 1; omega
  | false =>
    dsimp [offset,position]
    rw [show c+((2*m+1-2*(j.val+1):Nat):ℤ)=(c-2*((j.val+1:Nat):ℤ))+(2*(m:ℤ)+1) by omega,C.period]

theorem no_three {m : Nat} (hm : 2≤m) {p : ℤ → Point} {R : ℝ} (C : Cycle m p R)
    (c : ℤ) (a b d : Fin (2*m)) (ab : a≠b) (ad : a≠d) (bd : b≠d)
    (ra : sq (p c) (p (c+(a.val+1:Nat)))=sq (p c) (p (c+(b.val+1:Nat))))
    (rb : sq (p c) (p (c+(b.val+1:Nat)))=sq (p c) (p (c+(d.val+1:Nat)))) : False := by
  obtain ⟨sa,ia,ha⟩ := covered a
  obtain ⟨sb,ib,hb⟩ := covered b
  obtain ⟨sd,id,hd⟩ := covered d
  rw [ha,hb,agrees C,agrees C] at ra
  rw [hb,hd,agrees C,agrees C] at rb
  have same {f : Bool} (x y : Fin m)
      (eq : sq (p c) (p (position c f (x.val+1)))=sq (p c) (p (position c f (y.val+1)))) : x=y :=
    (strict_rows hm C c f).injective eq
  cases sa <;> cases sb <;> cases sd
  all_goals first
    | exact ab (Fin.ext (by have z := same _ _ ra; subst_vars; omega))
    | exact bd (Fin.ext (by have z := same _ _ rb; subst_vars; omega))
    | exact ad (Fin.ext (by have z := same _ _ (ra.trans rb); subst_vars; omega))

noncomputable def fiber (m : Nat) (p : ℤ → Point) (c : ℤ) (d : ℝ) : Finset (Fin (2*m)) := by
  classical
  exact Finset.univ.filter (fun i : Fin (2*m) => sq (p c) (p (c+(i.val+1:Nat)))=d)

theorem fiber_card_le_two {m : Nat} (hm : 2≤m) {p : ℤ → Point} {R : ℝ} (C : Cycle m p R)
    (c : ℤ) (d : ℝ) : (fiber m p c d).card≤2 := by
  classical
  by_contra! many
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp many
  have atD {i : Fin (2*m)} (h : i∈fiber m p c d) :
      sq (p c) (p (c+(i.val+1:Nat)))=d := (Finset.mem_filter.mp h).2
  exact no_three hm C c i j k ij ik jk ((atD hi).trans (atD hj).symm) ((atD hj).trans (atD hk).symm)

end Erdos132.OddDiameterFibers
#print axioms Erdos132.OddDiameterFibers.bisectors
#print axioms Erdos132.OddDiameterFibers.next_radius
#print axioms Erdos132.OddDiameterFibers.strict_rows
#print axioms Erdos132.OddDiameterFibers.no_three
#print axioms Erdos132.OddDiameterFibers.fiber_card_le_two
