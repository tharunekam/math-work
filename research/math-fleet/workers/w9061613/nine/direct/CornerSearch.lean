import SectorSearch
namespace PentominoCornerSearch
open PentominoSector18.Search (Consistent no_overlap consistent_add)

abbrev Node := Nat × List Nat

def paired (test : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [],[] => true
  | k::ks,q::qs => test k q && paired test ks qs
  | _,_ => false

theorem paired_member {test : Nat→Nat→Bool} {keys moves : List Nat} {q : Nat}
    (ok : paired test keys moves=true) (mem : q∈moves) : ∃ k, test k q=true := by
  induction keys generalizing moves with
  | nil =>
    cases moves <;> simp_all [paired]
  | cons first keys ih =>
    cases moves with
    | nil => cases mem
    | cons a rest =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with same|inside
      · exact ⟨first,same.symm ▸ head⟩
      · exact ih tail inside

def check (core : Nat→Bool) (ways : Nat→List Nat) (nodes : Nat→Node) :
    Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | fuel+1,id,used =>
    let (p,children) := nodes id
    (core p && !used.testBit p) &&
      paired (fun child move => check core ways nodes fuel child (used ||| move)) children
        ((ways p).filter fun q => (q &&& used)==0)

/-- A certificate needs only a free core pivot and one recursive refutation
for every disjoint shape that can cover that pivot. The two initially marked
physical holes are never offered as placements. -/
theorem check_sound (core : Nat→Bool) (ways : Nat→List Nat) (nodes : Nat→Node)
    (holes : Nat) (chosen : Nat→Prop)
    (covers : ∀ p, core p=true → holes.testBit p=false →
      ∃ q∈ways p, chosen q ∧ q.testBit p=true)
    (apart : ∀ a b, chosen a → chosen b → a≠b →
      ∀ j, a.testBit j=true → b.testBit j=false) :
    ∀ fuel id used, (∀ j, holes.testBit j=true → used.testBit j=true) →
      Consistent chosen used → check core ways nodes fuel id used=true → False := by
  intro fuel
  induction fuel with
  | zero => intro id used _ _ bad; cases bad
  | succ fuel ih =>
    intro id used included consistent ok
    let p := (nodes id).1
    let kids := (nodes id).2
    change (core p && !used.testBit p) &&
      paired (fun child move => check core ways nodes fuel child (used ||| move)) kids
        ((ways p).filter fun q => (q &&& used)==0) = true at ok
    obtain ⟨guard,every⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨needed,empty⟩ := Bool.and_eq_true_iff.mp guard
    have free : used.testBit p=false := by simpa using empty
    have notHole : holes.testBit p=false := by
      cases h : holes.testBit p with
      | false => rfl
      | true => have bad := included p h; simp [free] at bad
    obtain ⟨q,hq,selected,hit⟩ := covers p needed notHole
    have outside : ∀ j, q.testBit j=true → used.testBit j=false := by
      rcases consistent q selected with stays|within
      · exact stays
      · have bad := within p hit; simp [free] at bad
    have move := List.mem_filter.mpr (p:=fun t => (t &&& used)==0)
      (⟨hq,by simp [no_overlap outside]⟩ : q∈ways p ∧ ((q &&& used)==0)=true)
    obtain ⟨child,next⟩ := paired_member every move
    exact ih child (used ||| q) (fun j hj => by simp [included j hj])
      (consistent_add consistent selected apart) next

end PentominoCornerSearch
#print axioms PentominoCornerSearch.check_sound
