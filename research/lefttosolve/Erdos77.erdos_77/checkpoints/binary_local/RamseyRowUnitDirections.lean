import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

namespace Erdos77RowBalls

variable {V : Type*} [DecidableEq V]

/-- Two rows differ on coordinate a and agree on the other tested coordinates. -/
def UnitPair (R : Finset (Finset V)) (T : Finset V) (a : V) : Prop :=
  ∃p∈R,∃q∈R,a∈p ∧ a∉q ∧ ∀x∈T,x≠a → (x∈p ↔ x∈q)

def restrictions (R : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  R.image (fun r => T∩r)

private theorem restrict_again (R : Finset (Finset V)) {E T : Finset V} (sub : E⊆T) :
    (restrictions R T).image (fun r => E∩r)=restrictions R E := by
  unfold restrictions
  rw [Finset.image_image]
  have f : (fun x : Finset V => E∩(T∩x))=(fun x : Finset V => E∩x) := by
    funext x
    rw [←Finset.inter_assoc,Finset.inter_eq_left.mpr sub]
  exact congrArg (fun g : Finset V → Finset V => R.image g) f

/-- If a flip pair occurs in the new coordinate, projection onto the
smaller coordinate set loses at least one distinct row. -/
theorem restrictions_grow (R : Finset (Finset V)) (E : Finset V) {a : V}
    (new : a∉E) (pair : UnitPair R (insert a E) a) :
    (restrictions R E).card<(restrictions R (insert a E)).card := by
  classical
  let T:=insert a E
  let F:=restrictions R T
  obtain ⟨p,hp,q,hq,ap,aq,agree⟩:=pair
  have fp : T∩p∈F:=Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have fq : T∩q∈F:=Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have atT : a∈T:=Finset.mem_insert_self _ _
  have neq : T∩p≠T∩q := by
    intro eqn
    have hit : a∈T∩q:=eqn ▸ Finset.mem_inter.mpr ⟨atT,ap⟩
    exact aq (Finset.mem_inter.mp hit).2
  have eqn : E∩(T∩p)=E∩(T∩q) := by
    ext x
    by_cases xe : x∈E
    · have xt : x∈T:=Finset.mem_insert_of_mem xe
      have xa : x≠a:=fun eq => new (eq ▸ xe)
      simp only [Finset.mem_inter,xe,xt,true_and]
      exact agree x xt xa
    · simp only [Finset.mem_inter,xe,false_and]
  have proj : F.image (fun r => E∩r)=restrictions R E :=
    restrict_again R (Finset.subset_insert _ _)
  have le : (restrictions R E).card≤F.card:=proj ▸ Finset.card_image_le
  apply lt_of_le_of_ne le
  intro equal
  have counts : (F.image (fun r => E∩r)).card=F.card := by rw [proj];exact equal
  have inj:=Finset.injOn_of_card_image_eq counts
  exact neq (inj fp fq eqn)

/-- Every coordinate supporting a unit difference consumes a distinct
increment in the size of the row family. -/
theorem unit_directions_card (R : Finset (Finset V)) (rows : R.Nonempty) (T : Finset V)
    (all : ∀a∈T,UnitPair R T a) : T.card+1≤(restrictions R T).card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have ne : (restrictions R ∅).Nonempty:=rows.image _
    have pos:=Finset.card_pos.mpr ne
    simpa only [Finset.card_empty,Nat.zero_add] using pos
  | @insert a E new ih =>
    have old (x : V) (hx : x∈E) : UnitPair R E x := by
      obtain ⟨p,hp,q,hq,xp,xq,agree⟩:=all x (Finset.mem_insert_of_mem hx)
      exact ⟨p,hp,q,hq,xp,xq,fun y hy ne=>agree y (Finset.mem_insert_of_mem hy) ne⟩
    have grow:=restrictions_grow R E new (all a (Finset.mem_insert_self _ _))
    have base:=ih old
    rw [Finset.card_insert_of_notMem new]
    omega

/-- At most t rows on t nonempty coordinates omit at least one unit direction. -/
theorem exists_missing_direction (R : Finset (Finset V)) (T : Finset V)
    (tn : T.Nonempty) (size : R.card≤T.card) :
    ∃a∈T,¬UnitPair R T a := by
  classical
  by_contra! all
  obtain ⟨a,ha⟩:=tn
  obtain ⟨p,hp,_⟩:=all a ha
  have lower:=unit_directions_card R ⟨p,hp⟩ T all
  have upper : (restrictions R T).card≤R.card:=Finset.card_image_le
  omega

end Erdos77RowBalls

#print axioms Erdos77RowBalls.restrictions_grow
#print axioms Erdos77RowBalls.unit_directions_card
#print axioms Erdos77RowBalls.exists_missing_direction
