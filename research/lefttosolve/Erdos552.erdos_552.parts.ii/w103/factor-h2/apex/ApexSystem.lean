import ApexAmbient
import ApexDegree
import ApexPorts
import WithinClass

/-! Construct the graph for any supplied choice of within-class matchings.
The adjacency characterization preserves the individual missing edges and spokes. -/
namespace Ramsey552.ApexSystem
open EdgePentagons RegularOrders PrimeFiber ApexPorts

def switched {V J : Type} {k : Nat} (g : Graph V) (ambient : Graph (Sum V J))
    (P Q : J×Fin k → V) (M : J×Fin k → J×Fin k) (inv : ∀a,M (M a)=a)
    (old : ∀x y,g.adj x y → ambient.adj (.inl x) (.inl y))
    (apex : ∀a,ambient.adj (.inr a.1) (.inl (P a)))
    (inside : ∀a,ambient.adj (.inl (Q a)) (.inl (Q (M a)))) : Graph (Sum V J) := by
  let adj := ApexDegree.Adj g P Q M
  have sub (x y : Sum V J) (h : adj x y) : ambient.adj x y := by
    cases x <;> cases y
    · rcases h with ⟨edge,_,_⟩|⟨a,ha,hb⟩
      · exact old _ _ edge
      · subst_vars;exact inside a
    · obtain ⟨i,eq⟩ := h;subst_vars;exact ambient.symm (apex (_,i))
    · obtain ⟨i,eq⟩ := h;subst_vars;exact apex (_,i)
    · exact h.elim
  exact {adj:=adj, loopless:=fun x h=>ambient.loopless x (sub _ _ h),
         symm:=by
           intro x y edge;cases x <;> cases y
           · rcases edge with ⟨h,one,two⟩|⟨a,ha,hb⟩
             · exact Or.inl ⟨g.symm h,two,one⟩
             · exact Or.inr ⟨M a,hb,(congrArg Q (inv a)).trans ha⟩
           all_goals exact edge,
         unique:=fun ne xa ya xb yb=>ambient.unique ne (sub _ _ xa) (sub _ _ ya) (sub _ _ xb) (sub _ _ yb)}

theorem relabel {t p r k : Nat} (pos : 0<p) {g : Graph (Sum (Vertex t p) (Fin r))}
    (reg : Degree g k) : ExistsAt k (t*p+r) := by
  let f : Sum (Vertex t p) (Fin r) → Sum (Fin (t*p)) (Fin r) := Sum.map encode id
  let b : Sum (Fin (t*p)) (Fin r) → Sum (Vertex t p) (Fin r) := Sum.map (decode pos) id
  have bf (x) : b (f x)=x := by cases x <;> simp [b,f,Sum.map,decode_encode]
  have fb (x) : f (b x)=x := by cases x <;> simp [b,f,Sum.map,encode_decode]
  exact sum_order _ (transport_degree reg f b bf fb)

def oldGraph {k t p : Nat} (even : k%2=0) (room : k<t) (region : t≤p)
    (prime : PrimeRuler.PrimeDivisor p) :=
  PrimeFiber.graph (PrimeFiberOrders.ClassAdj (k:=k)) (PrimeFiberOrders.symmetric even room)
    (PrimeFiberOrders.irreflexive room) region prime

def partner {k t r p : Nat} (cap : r≤t) (fiber : ∀ j : Fin t, WithinClass.Matching j p k)
    (a : Fin r×Fin k) : Fin r×Fin k := (a.1,(fiber (successor (label cap a.1))).flip a.2)

theorem from_matchings {t p r k : Nat} (two : 2≤k) (even : k%2=0) (room : k<t)
    (region : t≤p) (pos : 0<p) (prime : PrimeRuler.PrimeDivisor p) (cap : r≤t)
    (fiber : ∀j : Fin t, WithinClass.Matching j p k) :
    ∃ g : Graph (Sum (Vertex t p) (Fin r)), Degree g k ∧
      (∀ x y, g.adj x y ↔ ApexDegree.Adj (oldGraph even room region prime)
        (source cap pos (fun j=>(fiber j).chosen)) (donor cap (fun j=>(fiber j).chosen))
        (partner cap fiber) x y) ∧ (∀x y,g.adj x y → ApexAmbient.Adj (label cap) x y) := by
  let chosen := fun j : Fin t => (fiber j).chosen
  let g := PrimeFiber.graph (PrimeFiberOrders.ClassAdj (k:=k)) (PrimeFiberOrders.symmetric even room)
    (PrimeFiberOrders.irreflexive room) region prime
  let ambient := ApexAmbient.graph (label cap) (fun i j eq=>Fin.ext (congrArg (fun z : Fin t=>z.val) eq)) region prime
  let P := source cap pos chosen
  let Q := donor cap chosen
  let M (a : Fin r×Fin k) := (a.1,(fiber (successor (label cap a.1))).flip a.2)
  have inv (a) : M (M a)=a := Prod.ext rfl ((fiber (successor (label cap a.1))).twice a.2)
  have different (a) : Q a≠Q (M a) := by
    intro eq
    have indices := donor_inj cap chosen (fun j=>(fiber j).injective) _ _ eq
    exact (fiber (successor (label cap a.1))).noFixed a.2 (congrArg Prod.snd indices).symm
  have oldSub (x y) (h : g.adj x y) : ambient.adj (.inl x) (.inl y) :=
    ⟨fun eq=>g.loopless y (eq ▸ h),h.2⟩
  have joinSub (a) : ambient.adj (.inl (Q a)) (.inl (Q (M a))) :=
    ⟨different a,(fiber (successor (label cap a.1))).block a.2⟩
  have addSub (a : Fin r×Fin k) : ambient.adj (.inr a.1) (.inl (P a)) := rfl
  let out := switched g ambient P Q M inv oldSub addSub joinSub
  have oldEdge (a) : g.adj (P a) (Q a) :=
    ⟨adjacent two _,PrimeFiber.symmetric (neighbor_block pos (Q a) (label cap a.1))⟩
  have fresh (a) : ¬g.adj (Q a) (Q (M a)) :=
    fun edge=>PrimeFiberOrders.irreflexive room _ edge.1
  have regular : Degree g k := PrimeFiber.degree (E:=PrimeFiberOrders.ClassAdj (k:=k))
    (PrimeFiberOrders.symmetric even room) (PrimeFiberOrders.irreflexive room) region pos prime
    (PrimeFiberOrders.class_degree room)
  refine ⟨out,?_,fun _ _=>Iff.rfl,?_⟩
  · exact ApexDegree.degree g P Q M regular
      (source_inj cap pos chosen (fun j=>(fiber j).injective))
      (donor_inj cap chosen (fun j=>(fiber j).injective)) oldEdge fresh
      (no_back cap (by omega) pos chosen) out (fun _ _=>Iff.rfl)
  · intro x y h
    change ApexDegree.Adj g P Q M x y at h
    cases x <;> cases y
    · rcases h with ⟨edge,_,_⟩|⟨a,ha,hb⟩
      · exact oldSub _ _ edge
      · subst_vars;exact joinSub a
    · obtain ⟨i,eq⟩ := h;subst_vars;exact ambient.symm (addSub (_,i))
    · obtain ⟨i,eq⟩ := h;subst_vars;exact addSub (_,i)
    · exact h.elim

#print axioms from_matchings
end Ramsey552.ApexSystem
