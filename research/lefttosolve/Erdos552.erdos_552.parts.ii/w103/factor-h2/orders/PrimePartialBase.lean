import PrimeFiberOrders
import PrimeTruncate

/-! Circulant fibers with arbitrary distinct labels from the prime field. -/
namespace Ramsey552.PrimePartialBase
open Ramsey552.EdgePentagons Ramsey552.PrimeFiber Ramsey552.RegularOrders

def embed {t p : Nat} (label : Fin t → Fin p) (u : Vertex t p) : Vertex p p :=
  (label u.1,u.2)

theorem embed_injective {t p : Nat} {label : Fin t → Fin p}
    (inj : ∀ a b, label a=label b → a=b) (x y : Vertex t p)
    (e : embed label x=embed label y) : x=y :=
  Prod.ext (inj _ _ (congrArg Prod.fst e)) (congrArg (fun z : Vertex p p => z.2) e)

/-- The old graph uses exactly the circulant class edges and the ambient prime fiber blocks. -/
def graph {k t p : Nat} (even : k%2=0) (room : k<t)
    (prime : PrimeRuler.PrimeDivisor p) (label : Fin t → Fin p)
    (inj : ∀ i j, label i=label j → i=j) : Graph (Vertex t p) where
  adj x y := PrimeFiberOrders.ClassAdj (k:=k) x.1 y.1 ∧ Block (embed label x) (embed label y)
  symm h := ⟨PrimeFiberOrders.symmetric even room h.1,PrimeFiber.symmetric h.2⟩
  loopless x h := PrimeFiberOrders.irreflexive room x.1 h.1
  unique := by
    intro u v a b neq ua va ub vb
    have full {x y : Vertex t p}
        (h : PrimeFiberOrders.ClassAdj (k:=k) x.1 y.1 ∧ Block (embed label x) (embed label y)) :
        (PrimeTruncate.fullGraph prime).adj (embed label x) (embed label y) := by
      refine ⟨?_,h.2⟩
      intro e
      have same := inj _ _ e
      exact PrimeFiberOrders.irreflexive room x.1 (same ▸ h.1)
    exact embed_injective inj _ _ ((PrimeTruncate.fullGraph prime).unique
      (fun e => neq (embed_injective inj _ _ e)) (full ua) (full va) (full ub) (full vb))

theorem adj_iff {k t p : Nat} (even : k%2=0) (room : k<t)
    (prime : PrimeRuler.PrimeDivisor p) (label : Fin t → Fin p)
    (inj : ∀ i j, label i=label j → i=j) (u v : Vertex t p) :
    (graph even room prime label inj).adj u v ↔
    PrimeFiberOrders.ClassAdj (k:=k) u.1 v.1 ∧ Block (embed label u) (embed label v) := Iff.rfl

theorem ambient {k t p : Nat} {even : k%2=0} {room : k<t}
    {prime : PrimeRuler.PrimeDivisor p} {label : Fin t → Fin p}
    {inj : ∀ i j, label i=label j → i=j} {u v : Vertex t p}
    (h : (graph even room prime label inj).adj u v) :
    (PrimeTruncate.fullGraph prime).adj (embed label u) (embed label v) := by
  refine ⟨?_,h.2⟩
  intro e
  have same := inj _ _ e
  exact PrimeFiberOrders.irreflexive room u.1 (same ▸ h.1)

/-- Every class edge lifts to a perfect matching of its two full fibers. -/
theorem degree {k t p : Nat} (even : k%2=0) (room : k<t) (pos : 0<p)
    (prime : PrimeRuler.PrimeDivisor p) (label : Fin t → Fin p)
    (inj : ∀ i j, label i=label j → i=j) :
    Degree (graph even room prime label inj) k := by
  intro u
  obtain ⟨f,one,onto⟩ := PrimeFiberOrders.class_degree room u.1
  let target (j : Fin t) : Vertex t p := (j,(neighbor pos (embed label u) (label j)).2)
  have blocks (j : Fin t) : Block (embed label u) (embed label (target j)) :=
    neighbor_block pos (embed label u) (label j)
  refine ⟨fun i => target (f i),fun i j e => one i j (congrArg Prod.fst e),?_⟩
  intro y
  constructor
  · rintro ⟨edge,block⟩
    obtain ⟨i,hi⟩ := (onto y.1).mp edge
    refine ⟨i,embed_injective inj _ _ ?_⟩
    exact one_in_class (congrArg label hi) (PrimeFiber.symmetric (blocks (f i))) (PrimeFiber.symmetric block)
  · rintro ⟨i,rfl⟩
    exact ⟨(onto (f i)).mpr ⟨i,rfl⟩,blocks (f i)⟩

theorem consecutive {k t : Nat} (two : 2≤k) (a b : Fin t) (next : a.val+1=b.val) :
    PrimeFiberOrders.ClassAdj (k:=k) a b := by
  refine ⟨⟨0,by omega⟩,Or.inl ?_⟩
  have h : 0<k/2 := by omega
  simpa [PrimeFiberOrders.offset,h] using next

theorem paired {k t : Nat} (two : 2≤k) (a : Nat) (inside : 2*a+1<t) :
    PrimeFiberOrders.ClassAdj (k:=k) ⟨2*a,by omega⟩ ⟨2*a+1,inside⟩ :=
  consecutive two _ _ rfl

#print axioms graph
#print axioms ambient
#print axioms degree
#print axioms paired
end Ramsey552.PrimePartialBase
