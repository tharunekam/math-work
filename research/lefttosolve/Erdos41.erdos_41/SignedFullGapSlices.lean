module
prelude
public import SignedForwardGapFibres
public import Init.Classical

@[expose] public section
namespace Erdos41.SignedFullGapSlices
open ForwardGapIncidences SignedForwardGapFibres ListTripleBridge

/-- The complete positive difference set, including differences with arbitrarily high endpoints. -/
def Gap (P : Nat → Prop) (d : Nat) : Prop := 0<d ∧ ∃ l,P l ∧ P (l+d)

def Hit (P : Nat → Prop) (a : Nat) (t : Int) : Prop := ∃ d,Gap P d ∧ (d:Int)-a=t

noncomputable def hits (P : Nat → Prop) (anchors : List Nat) (t : Int) : List Nat := by
  classical
  exact anchors.filter (fun a => decide (Hit P a t))

private theorem member (P : Nat → Prop) (anchors : List Nat) (t : Int) (a : Nat) :
    a∈hits P anchors t ↔ a∈anchors ∧ Hit P a t := by
  classical
  simp only [hits,List.mem_filter,decide_eq_true_eq]

private theorem witnessed {P : Nat → Prop} {a : Nat} (old : P a) {t : Int} (hit : Hit P a t) :
    ∃ r : Incidence,r.anchor=a ∧ Sites P r ∧ value r=t := by
  obtain ⟨d,⟨pos,l,low,high⟩,eq⟩ := hit
  exact ⟨⟨a,l,l+d⟩,rfl,⟨old,low,high,by change l<l+d; omega⟩,
    by change ((l+d:Nat):Int)-l-a=t; omega⟩

/-- The signed slice at a reflected old site is exactly its strict upper tail of anchors. -/
theorem native_iff {P : Nat → Prop} (B : Unique P) {a u : Nat} (old : P a) (site : P u) :
    Hit P a (-(u:Int)) ↔ u<a := by
  constructor
  · intro hit
    obtain ⟨r,ar,data,eq⟩ := witnessed old hit
    obtain ⟨same,low⟩ := (native B r data u site).mp eq
    have lt := data.2.2.2
    omega
  · intro lt
    refine ⟨a-u,⟨by omega,u,site,?_⟩,?_⟩
    · exact (show u+(a-u)=a by omega).symm ▸ old
    · omega

theorem native_slice {P : Nat → Prop} (B : Unique P) (anchors : List Nat)
    (old : ∀ a∈anchors,P a) (u : Nat) (site : P u) :
    hits P anchors (-(u:Int))=anchors.filter (fun a => decide (u<a)) := by
  classical
  unfold hits
  apply List.filter_congr
  intro a mem
  simp only [native_iff B (old a mem) site]

/-- At a nonnative signed value, at most two distinct original anchors hit the full global
positive difference set. The realizing edges may lie outside the finite list. -/
theorem nonnative {P : Nat → Prop} (B : Unique P) (anchors : List Nat)
    (distinct : anchors.Nodup) (old : ∀ a∈anchors,P a) (t : Int)
    (apart : ∀ u,P u → t≠-(u:Int)) : (hits P anchors t).length≤2 := by
  classical
  let ls := hits P anchors t
  have choice (a : Nat) (h : a∈ls) : ∃ r : Incidence,r.anchor=a ∧ Sites P r ∧ value r=t := by
    obtain ⟨mem,hit⟩ := (member P anchors t a).mp h
    exact witnessed (old a mem) hit
  let r (a : Nat) := if h : a∈ls then (choice a h).choose else ⟨a,0,0⟩
  have chosen (a : Nat) (h : a∈ls) : (r a).anchor=a ∧ Sites P (r a) ∧ value (r a)=t := by
    simpa only [r,dif_pos h] using (choice a h).choose_spec
  let events := ls.map r
  have given {e : Incidence} (h : e∈events) : Sites P e ∧ value e=t := by
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    exact (chosen a mem).2
  have ns : ls.Nodup := List.Nodup.sublist List.filter_sublist distinct
  have ds : events.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ns
    intro a a' ha hb ne eq
    exact ne ((chosen a ha).1.symm.trans ((congrArg Incidence.anchor eq).trans (chosen a' hb).1))
  have bound := proper B events [t] ds (fun e he => (given he).1) (by
    intro e he eq
    obtain ⟨data,ev⟩ := given he
    have neg : value e=-(e.low:Int) := (native B e data e.low data.2.1).mpr ⟨eq.symm,rfl⟩
    exact (apart e.low data.2.1) (ev.symm.trans neg)) (by
    intro e he
    exact List.mem_singleton.mpr (given he).2)
  simpa only [events,List.length_map,List.length_cons,List.length_nil,Nat.mul_one] using bound

end Erdos41.SignedFullGapSlices
#print axioms Erdos41.SignedFullGapSlices.native_iff
#print axioms Erdos41.SignedFullGapSlices.native_slice
#print axioms Erdos41.SignedFullGapSlices.nonnative
