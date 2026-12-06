module
prelude
public import ListTripleBridge
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.RainbowPairCodegree

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀x, x∈[a,b,c] → P x := by
  intro x h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> assumption

/-- A difference of old pair sums cannot be a nonzero difference of high vertices. -/
theorem excludes_vertex_difference {P : Nat → Prop} (unique : ListTripleBridge.Unique P)
    {u v w z x y : Nat} (hu : P u) (hv : P v) (hw : P w) (hz : P z) (hx : P x) (hy : P y)
    (xw : x ≠ w) (xz : x ≠ z) (eq : (u:Int)+v-w-z=(y:Int)-x) : x=y := by
  have hp : [x,u,v].Perm [y,w,z] :=
    unique _ _ (supported hx hu hv) (supported hy hw hz) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hm := hp.mem_iff.mp (show x∈[x,u,v] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

structure Record where
  a : Nat
  b : Nat
  c : Nat
  e : Nat

def delta (r : Record) : Int := (r.a:Int)+r.b-r.c-r.e

/-- The two mixed pairs have the same colour order. -/
def Coloured (paint : Nat → Bool) (r : Record) : Prop :=
  paint r.a=true ∧ paint r.b=false ∧ paint r.c=true ∧ paint r.e=false

def Valid (P : Nat → Prop) (r : Record) : Prop := P r.a ∧ P r.b ∧ P r.c ∧ P r.e

theorem recover {P : Nat → Prop} (unique : ListTripleBridge.Unique P) (paint : Nat → Bool)
    (r s : Record) (vr : Valid P r) (vs : Valid P s) (cr : Coloured paint r) (cs : Coloured paint s)
    (proper : r.b ≠ r.e) (ea : r.a=s.a) (same : delta r=delta s) : r=s := by
  rcases r with ⟨a,b,c,e⟩
  rcases s with ⟨a',b',c',e'⟩
  change a=a' at ea
  change b≠e at proper
  change (a:Int)+b-c-e=(a':Int)+b'-c'-e' at same
  change P a ∧ P b ∧ P c ∧ P e at vr
  change P a' ∧ P b' ∧ P c' ∧ P e' at vs
  change paint a=true ∧ paint b=false ∧ paint c=true ∧ paint e=false at cr
  change paint a'=true ∧ paint b'=false ∧ paint c'=true ∧ paint e'=false at cs
  have hp : [c',b,e'].Perm [c,b',e] :=
    unique _ _ (supported vs.2.2.1 vr.2.1 vs.2.2.2) (supported vr.2.2.1 vs.2.1 vr.2.2.2)
      rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hm := hp.mem_iff.mp (show c'∈[c',b,e'] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have ne₁ : c'≠b' := fun h => Bool.noConfusion (cs.2.2.1.symm.trans ((congrArg paint h).trans cs.2.1))
  have ne₂ : c'≠e := fun h => Bool.noConfusion (cs.2.2.1.symm.trans ((congrArg paint h).trans cr.2.2.2))
  have ec : c'=c := by omega
  subst c'
  have hm' := hp.cons_inv.mem_iff.mp (show b∈[b,e'] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm'
  have eb : b=b' := by omega
  have ee : e=e' := by omega
  cases ea
  cases eb
  cases ee
  rfl

/-- The number of common translated labels is bounded by one copy of the chosen
high colour class, for any list of distinct witness records. -/
theorem degree {P : Nat → Prop} (unique : ListTripleBridge.Unique P) (paint : Nat → Bool)
    (rows : List Record) (sites : List Nat) (d : Int) (distinct : rows.Nodup)
    (valid : ∀r∈rows,Valid P r ∧ Coloured paint r ∧ r.b≠r.e ∧ delta r=d)
    (covered : ∀r∈rows,r.a∈sites) : rows.length≤sites.length := by
  have nd : (rows.map Record.a).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro r s hr hs ne same
    apply ne
    exact recover unique paint r s (valid r hr).1 (valid s hs).1 (valid r hr).2.1
      (valid s hs).2.1 (valid r hr).2.2.1 same ((valid r hr).2.2.2.trans (valid s hs).2.2.2.symm)
  have sub : rows.map Record.a ⊆ sites := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact covered r hr
  simpa only [List.length_map] using nd.length_le_of_subset sub

end Erdos41.RainbowPairCodegree
#print axioms Erdos41.RainbowPairCodegree.excludes_vertex_difference
#print axioms Erdos41.RainbowPairCodegree.recover
#print axioms Erdos41.RainbowPairCodegree.degree
