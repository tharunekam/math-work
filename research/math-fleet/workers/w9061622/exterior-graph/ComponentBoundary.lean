module

public import QuotientCodegrees

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

def paritySide (a : Fin 4) : Fin 2 := ⟨a.val%2,Nat.mod_lt _ (by decide)⟩
def hubIndex (a : Fin 4) : Fin 6 := ⟨a.val%2,by omega⟩
def singleIndex (a : Fin 4) : Fin 6 := ⟨2+a.val,by omega⟩

/-- The exterior incidence of one square consists of two shared hubs and
four private exterior vertices, one per core vertex of this component. -/
structure SixBoundary (F : Family p s q) (i : Fin p) where
  point : Fin 6 → Fin s
  injective : HostCubic.Injective point
  incidence : ∀ a w, F.adjacent (.inl (F.label i a)) (.inr w)=true ↔
      w=point (hubIndex a) ∨ w=point (singleIndex a)

private def leftPos (x : Fin 2) : Fin 4 := ⟨x.val,by omega⟩
private def rightPos (x : Fin 2) : Fin 4 := ⟨x.val+2,by omega⟩

private theorem parFacts : ∀ x : Fin 2, leftPos x≠rightPos x ∧ paritySide (leftPos x)=x ∧
    paritySide (rightPos x)=x ∧ ∀ a : Fin 4, paritySide a=x ↔ a=leftPos x ∨ a=rightPos x := by decide

private theorem shared_parity (F : Family p s q) (i : Fin p) {a b : Fin 4} {w : Fin s}
    (ea : F.adjacent (.inl (F.label i a)) (.inr w)=true)
    (eb : F.adjacent (.inl (F.label i b)) (.inr w)=true) : paritySide a=paritySide b := by
  apply Classical.byContradiction
  intro ne
  have nd : F.label i a≠F.label i b := fun e => ne (congrArg paritySide (F.injective i e))
  exact ((F.leave i a _ (fun e => nd (Sum.inl.inj e))).mpr
    ⟨b,rfl,fun h => ne (Fin.ext h)⟩) ⟨_,ea,eb⟩

private theorem ext_hub (F : Family p s q) (i : Fin p) (t : Fin 2) :
    ∃ w : Fin s, F.adjacent (.inl (F.label i (leftPos t))) (.inr w)=true ∧
      F.adjacent (.inl (F.label i (rightPos t))) (.inr w)=true := by
  obtain ⟨diff,l,r,_⟩ := parFacts t
  have common : ∃ w : Vertex p s, F.adjacent (.inl (F.label i (leftPos t))) w=true ∧
      F.adjacent (.inl (F.label i (rightPos t))) w=true := by
    apply Classical.byContradiction
    intro none
    have nd : F.label i (leftPos t)≠F.label i (rightPos t) := fun e => diff (F.injective i e)
    obtain ⟨b,eq,op⟩ := (F.leave i _ _ (fun e => nd (Sum.inl.inj e))).mp none
    have ab : rightPos t=b := F.injective i (Sum.inl.inj eq)
    exact op (congrArg Fin.val (l.trans (r.symm.trans (congrArg paritySide ab))))
  obtain ⟨w,ea,eb⟩ := common
  cases w with
  | inr w => exact ⟨w,ea,eb⟩
  | inl u =>
    obtain ⟨j,b,rfl⟩ := F.cover u
    rcases square_block_dihedral F i j with empty|⟨f,d,edges⟩
    · change squareBlock F i j (leftPos t) b=true at ea
      rw [empty] at ea
      contradiction
    · exact False.elim (diff (d.1 (((edges _ _).mp ea).trans ((edges _ _).mp eb).symm)))

private def choosePoints (h : Fin 2 → Fin s) (v : Fin 4 → Fin s) (b : Fin 6) : Fin s :=
  if e : b.val<2 then h ⟨b.val,e⟩ else v ⟨b.val-2,by omega⟩

private theorem choose_hub (h : Fin 2 → Fin s) (v : Fin 4 → Fin s) (a : Fin 4) :
    choosePoints h v (hubIndex a)=h (paritySide a) := by simp [choosePoints,hubIndex,paritySide,Nat.mod_lt _ (by decide : 0<2)]

private theorem choose_single (h : Fin 2 → Fin s) (v : Fin 4 → Fin s) (a : Fin 4) :
    choosePoints h v (singleIndex a)=v a := by simp [choosePoints,singleIndex,show ¬2+a.val<2 by omega]

private theorem six_covered : ∀ b : Fin 6, (∃ t, b=hubIndex (leftPos t)) ∨ (∃ a, b=singleIndex a) := by decide

theorem six_boundary_exists (F : Family p s q) (i : Fin p) : Nonempty (SixBoundary F i) := by
  classical
  let H (t : Fin 2) := Classical.choose (ext_hub F i t)
  have hub (t) := Classical.choose_spec (ext_hub F i t)
  let adj (a : Fin 4) (w : Fin s) := F.adjacent (.inl (F.label i a)) (.inr w)=true
  have exactHub (a t) : adj a (H t) ↔ paritySide a=t := by
    constructor
    · intro e
      exact (shared_parity F i e (hub t).1).trans (parFacts t).2.1
    · intro eq
      rcases ((parFacts t).2.2.2 a).mp eq with rfl|rfl
      · exact (hub t).1
      · exact (hub t).2
  have spare (a : Fin 4) : ∃ v, v≠H (paritySide a) ∧ ∀ w, adj a w ↔ w=H (paritySide a) ∨ w=v := by
    have h := (exactHub a _).mpr rfl
    obtain ⟨x,y,ne,pair,_⟩ := core_gives_pair F (F.label i a)
    rcases (pair _).mp h with eq|eq
    · exact ⟨y,fun e => ne (eq.symm.trans e.symm), fun w => by rw [eq]; exact pair w⟩
    · exact ⟨x,fun e => ne (e.trans eq),fun w => by rw [eq,Or.comm]; exact pair w⟩
  let S (a : Fin 4) := Classical.choose (spare a)
  have spec (a) := Classical.choose_spec (spare a)
  have touch (a) : adj a (S a) := ((spec a).2 _).mpr (.inr rfl)
  have exactSingle (a b) : adj a (S b) ↔ a=b := by
    constructor
    · intro e
      by_cases eq : a=b
      · exact eq
      · have par := shared_parity F i e (touch b)
        have ne : F.label i a≠F.label i b := fun h => eq (F.injective i h)
        have same := F.squareFree _ _ _ _ (fun h => ne (Sum.inl.inj h)) e (touch b)
          ((exactHub a _).mpr par) ((exactHub b _).mpr rfl)
        exact False.elim ((spec b).1 (Sum.inr.inj same))
    · rintro rfl; exact touch a
  let P := choosePoints H S
  have formula (a w) : adj a w ↔ w=P (hubIndex a) ∨ w=P (singleIndex a) := by
    change adj a w ↔ w=choosePoints H S _ ∨ w=choosePoints H S _
    rw [choose_hub,choose_single]
    exact (spec a).2 w
  have patterns (a : Fin 4) (b : Fin 6) : adj a (P b) ↔ b=hubIndex a ∨ b=singleIndex a := by
    rcases six_covered b with ⟨t,rfl⟩|⟨d,rfl⟩
    · change adj a (choosePoints H S _) ↔ _
      rw [choose_hub,exactHub,(parFacts t).2.1]
      have fin : ∀ a : Fin 4, ∀ t : Fin 2, paritySide a=t ↔ hubIndex (leftPos t)=hubIndex a ∨ hubIndex (leftPos t)=singleIndex a := by decide
      exact fin a t
    · change adj a (choosePoints H S _) ↔ _
      rw [choose_single,exactSingle]
      have fin : ∀ a d : Fin 4, a=d ↔ singleIndex d=hubIndex a ∨ singleIndex d=singleIndex a := by decide
      exact fin a d
  refine ⟨⟨P,?_,formula⟩⟩
  intro b c e
  have distinguish : ∀ b c : Fin 6, (∀ a : Fin 4, (b=hubIndex a ∨ b=singleIndex a) ↔
      (c=hubIndex a ∨ c=singleIndex a)) → b=c := by decide
  exact distinguish b c (fun a => by rw [←patterns,←patterns,e])

#print axioms six_boundary_exists

end Erdos552.ExteriorGraph
