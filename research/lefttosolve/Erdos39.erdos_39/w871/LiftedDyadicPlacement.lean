prelude
import Arc123Arithmetic
import TwoLiftGap
import DyadicRowPlacement

namespace Erdos39.LiftedDyadicPlacement

open Erdos39.Arc123Arithmetic (quota p c old)
open Erdos39.TwoLiftGap (mark)
open Erdos39.DyadicRowPlacement (place row)

def PhysicalFamily : Prop :=
  ∃ R : Fin 52 → List Nat, ∃ U : Fin 52 → Nat,
    (∀ i, (R i).Nodup ∧ (R i).length=quota (72+i.val)) ∧
    (∀ i, ∀ x∈R i, ∀ y∈R i, x<y →
      (old:Int)<mark c p (U i) y-mark c p (U i) x ∧
      mark c p (U i) y-mark c p (U i) x < ((2^(72+i.val):Nat):Int)) ∧
    (∀ i j, ∀ a∈R i, ∀ b∈R i, ∀ x∈R j, ∀ y∈R j, a<b →
      mark c p (U i) b-mark c p (U i) a=mark c p (U j) y-mark c p (U j) x →
      i=j ∧ a=x ∧ b=y)

def HasRows : Prop :=
  ∃ F : Nat → List Nat,
    (∀ j, 72≤j → j<124 → (F j).Nodup ∧ (F j).length=quota j ∧
      ∀ x∈F j, 2^j≤x ∧ x<2^(j+1)) ∧
    (∀ j, 72≤j → j<124 → ∀ a∈F j, ∀ b∈F j, a<b → old<b-a) ∧
    (∀ j k, 72≤j → j<124 → 72≤k → k<124 →
      ∀ a∈F j, ∀ b∈F j, ∀ d∈F k, ∀ e∈F k,
        a<b → d<e → b-a=e-d → j=k ∧ a=d ∧ b=e)

private def value (U : Fin 52 → Nat) (i : Fin 52) (r : Nat) : Int := mark c p (U i) r

private def Placed (xs : List Nat) (f : Nat → Int) (j base : Nat) : Prop :=
  (xs.map (place j f base)).Nodup ∧ (xs.map (place j f base)).length=xs.length ∧
    (∀ z ∈ xs.map (place j f base), 2^j≤z ∧ z<2^(j+1)) ∧
    ∀ x∈xs, ∀ y∈xs, (place j f base y:Int)-(place j f base x:Int)=f y-f x

private theorem decode {xs : List Nat} {f : Nat → Int} {j base a b : Nat}
    (cert : Placed xs f j base)
    (increasing : ∀ x∈xs, ∀ y∈xs, x<y → (old:Int)<f y-f x)
    (ha : a∈xs.map (place j f base)) (hb : b∈xs.map (place j f base)) (hab : a<b) :
    ∃ x∈xs, ∃ y∈xs, x<y ∧ a=place j f base x ∧ b=place j f base y ∧
      (b:Int)-(a:Int)=f y-f x ∧ old<b-a := by
  obtain ⟨x,hx,ea⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,eb⟩ := List.mem_map.mp hb
  have he := cert.2.2.2 x hx y hy
  rw [ea,eb] at he
  have ho : (0:Int)<(old:Int) := by decide
  have hxy : x<y := by
    by_cases hg : y<x
    · have := increasing y hy x hx hg; omega
    · by_cases e : x=y
      · subst y; omega
      · omega
  have lower := increasing x hx y hy hxy
  exact ⟨x,hx,y,hy,hxy,ea.symm,eb.symm,he,by omega⟩

private def index (j : Nat) (lo : 72≤j) (hi : j<124) : Fin 52 := ⟨j-72,by omega⟩

private def extend (F : Fin 52 → List Nat) (j : Nat) : List Nat :=
  if h : 72≤j ∧ j<124 then F (index j h.1 h.2) else []

private theorem extend_at (F : Fin 52 → List Nat) {j : Nat} (lo : 72≤j) (hi : j<124) :
    extend F j=F (index j lo hi) := dif_pos ⟨lo,hi⟩

theorem from_physical (family : PhysicalFamily) : HasRows := by
  obtain ⟨R,U,sz,geom,unique⟩ := family
  have ho : (0:Int)<(old:Int) := by decide
  have exists_base (i : Fin 52) : ∃ base, Placed (R i) (value U i) (72+i.val) base := by
    have hp := (Erdos39.Arc123Arithmetic.quota_spec (72+i.val) (by omega)).1
    have cnt := (sz i).2
    have ne : R i≠[] := by intro h; rw [h] at cnt; simp only [List.length_nil] at cnt; omega
    obtain ⟨base,_,nd,len,loc,diff⟩ := row (j:=72+i.val) (R i) (value U i) ne (sz i).1 (by
      intro x hx y hy hxy
      obtain ⟨lower,upper⟩ := geom i x hx y hy hxy
      exact ⟨Int.lt_trans ho lower,upper⟩)
    exact ⟨base,nd,len,loc,diff⟩
  let base (i : Fin 52) := Classical.choose (exists_base i)
  have cert (i : Fin 52) : Placed (R i) (value U i) (72+i.val) (base i) :=
    Classical.choose_spec (exists_base i)
  let F (i : Fin 52) := (R i).map (place (72+i.val) (value U i) (base i))
  have inc (i : Fin 52) : ∀ x∈R i, ∀ y∈R i, x<y → (old:Int)<value U i y-value U i x :=
    fun x hx y hy h => (geom i x hx y hy h).1
  refine ⟨extend F,?_,?_,?_⟩
  · intro j lo hi
    rw [extend_at F lo hi]
    let i := index j lo hi
    have e : 72+i.val=j := by change 72+(j-72)=j; omega
    have nd := (cert i).1
    have cnt := (cert i).2.1.trans (sz i).2
    have loc := (cert i).2.2.1
    change (F i).Nodup ∧ (F i).length=quota j ∧ ∀ x∈F i, 2^j≤x ∧ x<2^(j+1)
    exact ⟨nd,by simpa only [e] using (show (F i).length=quota (72+i.val) from cnt),
      fun x hx => by simpa only [e] using loc x hx⟩
  · intro j lo hi a ha b hb hab
    rw [extend_at F lo hi] at ha hb
    exact (by
      obtain ⟨_,_,_,_,_,_,_,_,h⟩ := decode (cert (index j lo hi)) (inc _) ha hb hab
      exact h)
  · intro j k jl jh kl kh a ha b hb d hd e he hab hde hg
    rw [extend_at F jl jh] at ha hb
    rw [extend_at F kl kh] at hd he
    let i := index j jl jh
    let t := index k kl kh
    obtain ⟨x,hx,y,hy,hxy,ax,by',g1,_⟩ := decode (cert i) (inc _) ha hb hab
    obtain ⟨z,hz,w,hw,_,dz,ew,g2,_⟩ := decode (cert t) (inc _) hd he hde
    have hh : value U i y-value U i x=value U t w-value U t z := by omega
    obtain ⟨eq,xx,yy⟩ := unique i t x hx y hy z hz w hw hxy hh
    have ev := congrArg Fin.val eq
    change j-72=k-72 at ev
    have jk : j=k := by omega
    exact ⟨jk, ax.trans ((congrArg (fun it => place (72+it.val) (value U it) (base it) x) eq).trans
        ((congrArg (place (72+t.val) (value U t) (base t)) xx).trans dz.symm)),
      by'.trans ((congrArg (fun it => place (72+it.val) (value U it) (base it) y) eq).trans
        ((congrArg (place (72+t.val) (value U t) (base t)) yy).trans ew.symm))⟩

end Erdos39.LiftedDyadicPlacement
