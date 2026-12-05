import EdgePentagons

/-! A four-cycle is a cyclically adjacent sequence of four pairwise distinct vertices. -/
namespace Ramsey552.LiteralFour
open Ramsey552.EdgePentagons

def HasFour {V : Type} (adj : V→V→Prop) : Prop :=
  ∃ a b c d : V, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
    adj a b ∧ adj b c ∧ adj c d ∧ adj d a

private theorem ne_of_edge {V : Type} {adj : V→V→Prop} (loopless : Std.Irrefl adj)
    {a b : V} (e : adj a b) : a≠b := fun eq => loopless.irrefl a (eq ▸ e)

theorem no_four (g : Graph V) : ¬ HasFour g.adj := by
  rintro ⟨a,b,c,d,_,ac,_,_,bd,_,ab,bc,cd,da⟩
  exact bd (g.unique ac ab (g.symm bc) (g.symm da) cd)

theorem unique_of_no_four {V : Type} {adj : V→V→Prop} (symm : Std.Symm adj)
    (loopless : Std.Irrefl adj) (free : ¬HasFour adj) {a c b d : V}
    (ac : a≠c) (ab : adj a b) (cb : adj c b) (ad : adj a d) (cd : adj c d) : b=d := by
  apply Classical.byContradiction
  intro bd
  exact free ⟨a,b,c,d, ne_of_edge loopless ab, ac, ne_of_edge loopless ad,
    (ne_of_edge loopless cb).symm,bd,ne_of_edge loopless cd,
    ab,symm.symm _ _ cb,cd,symm.symm _ _ ad⟩

def pack {V : Type} (adj : V→V→Prop) (symm : Std.Symm adj) (loopless : Std.Irrefl adj)
    (free : ¬HasFour adj) : Graph V where
  adj := adj
  symm := symm.symm _ _
  loopless := loopless.irrefl
  unique := unique_of_no_four symm loopless free

theorem representable {V : Type} (adj : V→V→Prop) (symm : Std.Symm adj)
    (loopless : Std.Irrefl adj) : (¬HasFour adj) ↔ ∃ g : Graph V,g.adj=adj := by
  constructor
  · intro free;exact ⟨pack adj symm loopless free,rfl⟩
  · rintro ⟨g,rfl⟩;exact no_four g

#print axioms no_four
#print axioms unique_of_no_four
#print axioms representable
end Ramsey552.LiteralFour
