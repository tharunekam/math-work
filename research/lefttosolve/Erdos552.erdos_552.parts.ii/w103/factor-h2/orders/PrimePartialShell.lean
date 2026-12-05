import PartialSwitch
import PrimePartialCoordinates
import PrimePartialBase

/-! Repair the partial class on an arbitrary valid labeling of the full classes. -/
namespace Ramsey552.PrimePartialShell
open Ramsey552.EdgePentagons Ramsey552.PrimeFiber Ramsey552.RegularOrders Ramsey552.PrimePartialCoordinates

private def index {t p h : Nat} : Sum (Vertex t p) (Fin h) → Fin (t*p+h)
  | .inl u => glue (.inl (encode u))
  | .inr s => glue (.inr s)

private def unindex {t p h : Nat} (pos : 0<p) (i : Fin (t*p+h)) : Sum (Vertex t p) (Fin h) :=
  Sum.map (decode pos) id (split i)

private theorem unindex_index {t p h : Nat} (pos : 0<p) (u : Sum (Vertex t p) (Fin h)) :
    unindex pos (index u)=u := by
  cases u <;> simp [unindex,index,split_glue,Sum.map,decode_encode]

private theorem index_unindex {t p h : Nat} (pos : 0<p) (i : Fin (t*p+h)) :
    index (unindex pos i)=i := by
  have id := glue_split (a:=t*p) (b:=h) i
  generalize eq : split (a:=t*p) (b:=h) i=u at id
  cases u <;> simp [unindex,index,eq,Sum.map,encode_decode] at id ⊢ <;> exact id

theorem possible_of_labeling {k t p h : Nat}
    (two : 2≤k) (even : k%2=0) (room : k<t) (pos : 0<p) (odd : p%2=1)
    (prime : PrimeRuler.PrimeDivisor p) (hr : h≤p)
    (L : Fin t→Fin p) (one : ∀i j,L i=L j → i=j) (nz : ∀i,(L i).val≠0)
    (pairs : Pairs (k:=k) room L) : ExistsAt k (t*p+h) := by
  let partialLabel : Fin h→Fin p := PrimePartialLabels.embed hr
  let sigma : Fin h→Fin h := PrimePartialLabels.reflect
  let place : Sum (Vertex t p) (Fin h) → Vertex p p
    | .inl u => PrimePartialBase.embed L u
    | .inr s => (⟨0,pos⟩,partialLabel s)
  have pinj (u v : Sum (Vertex t p) (Fin h)) (eq : place u=place v) : u=v := by
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (PrimePartialBase.embed_injective one _ _ eq)
      | inr b => exact False.elim (nz a.1 (congrArg (fun x : Vertex p p => x.1.val) eq))
    | inr a =>
      cases v with
      | inl b => exact False.elim (nz b.1 (congrArg (fun x : Vertex p p => x.1.val) eq.symm))
      | inr b => exact congrArg Sum.inr (PrimePartialLabels.injective hr a b (congrArg Prod.snd eq))
  let ambient := transport (PrimeTruncate.fullGraph prime) place pinj
  let old := PrimePartialBase.graph even room prime L one
  let port (q : Fin h × Fin k) : Vertex t p := (fullClass room q.2,negative (partialLabel q.1))
  let mate (q : Fin h × Fin k) : Fin h × Fin k := (sigma q.1,flip even q.2)
  have inv (q : Fin h × Fin k) : mate (mate q)=q :=
    Prod.ext (PrimePartialLabels.reflect_twice q.1) (flip_twice even q.2)
  have old_sub (x y : Vertex t p) (edge : old.adj x y) : ambient.adj (.inl x) (.inl y) :=
    PrimePartialBase.ambient edge
  have added (s : Fin h) (i : Fin k) : ambient.adj (.inr s) (.inl (port (s,i))) := by
    change (⟨0,pos⟩ : Fin p)≠L (fullClass room i) ∧
      Block (⟨0,pos⟩,partialLabel s) (L (fullClass room i),negative (partialLabel s))
    refine ⟨fun e => nz _ (congrArg Fin.val e.symm),?_⟩
    change (p : Int) ∣ ((partialLabel s).val : Int) + (negative (partialLabel s)).val -
      ((0 : Nat) : Int)*(L (fullClass room i)).val
    simpa only [Int.natCast_zero,Int.zero_mul,Int.sub_zero] using neg_sum (partialLabel s)
  have punique (q z : Fin h × Fin k) (e : port q=port z) : q=z := by
    have es := PrimePartialLabels.injective hr q.1 z.1 (neg_injective (congrArg Prod.snd e))
    have ei := congrArg (fun u : Vertex t p => u.1.val) e
    exact Prod.ext es (Fin.ext ei)
  have matched (q : Fin h × Fin k) : old.adj (port q) (port (mate q)) := by
    refine ⟨?_,?_⟩
    · rcases flip_step even q.2 with forward|reverse
      · exact PrimePartialBase.consecutive two _ _ forward
      · exact PrimeFiberOrders.symmetric even room (PrimePartialBase.consecutive two _ _ reverse)
    · exact matched_block _ _ _ _ (paired_product even room L pairs q.2)
        (PrimePartialLabels.sum_reflect hr odd q.1)
  have regular := PartialSwitch.degree ambient port mate inv old_sub added punique matched
    (PrimePartialBase.degree even room pos prime L one)
  exact ⟨_,transport_degree regular index (unindex pos) (unindex_index pos) (index_unindex pos)⟩

#print axioms possible_of_labeling
end Ramsey552.PrimePartialShell
