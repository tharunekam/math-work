import APPlacements
import APFromModel
import NegativeClause

/-! Two further templates use the true external red point supplied by the endpoint-pair clauses. -/

namespace GreenAPEndpoint
open GreenAPWindow

def shifted (f : Nat → Bool) (i : Nat) : Bool := GreenHitting.extend f (i+1)

theorem shifted_APs (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    RedFree 278 (shifted f) ∧ BlueFree 278 (shifted f) := by
  constructor
  · intro a d hd _ ha hm he
    apply GreenHitting.noTriple_of_cnf hf (a+1) d hd ha
    · simpa only [shifted, show a+d+1 = a+1+d by omega] using hm
    · simpa only [shifted, show a+2*d+1 = a+1+2*d by omega] using he
  · intro a d hd lim
    by_cases inside : a+1+16*d < 278
    · obtain ⟨x,hx,hr⟩ := (GreenHitting.edges_of_cnf hf).long (a+1) d hd inside
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      refine ⟨⟨j,List.mem_range.mp hj⟩, ?_⟩
      simpa only [shifted, show a+j*d+1 = a+1+j*d by omega] using hr
    · have endpoint : a+16*d+1 = 278 := by omega
      refine ⟨⟨16,by decide⟩, ?_⟩
      change GreenHitting.extend f (a+16*d+1) = true
      simp [endpoint, GreenHitting.extend]

private theorem shift_excluded {a b : List Nat} {f : Nat → Bool}
    (inBounds : a.all (fun x => decide (x+1 ∈ b ∧ x+1 < 278)) = true)
    (exc : ¬ ∀ x ∈ a, shifted f x = true) : ¬ ∀ y ∈ b, f y = true := by
  intro red
  apply exc
  intro x hx
  have h := of_decide_eq_true (List.all_eq_true.mp inBounds x hx)
  simpa only [shifted, GreenHitting.extend, if_pos h.2] using red (x+1) h.1

def reverse23 : List Nat := [37,50,69,94,95,108,129,133]
def forward23 : List Nat := [168,172,193,206,207,232,251,264]
def placements : List (List Nat) := [reverse23,forward23]

theorem endpointTwo_given (k : TemplateExcluded) (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) : AllExcluded f placements := by
  obtain ⟨hr,hp⟩ := shifted_APs f hf
  exact ⟨shift_excluded (a := cells22) (b := reverse23) (by decide +kernel) (exclude22 k hr hp),
    shift_excluded (a := cells45) (b := forward23) (by decide +kernel) (exclude45 k hr hp),trivial⟩

theorem signed_given (k : TemplateExcluded) (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {cells : List Nat} (hm : cells ∈ placements) :
    Green17Bridge.CNF.Clause.eval f (cells.map (fun x => (x,false))) = true :=
  W117Learned.negativeClause cells f (excluded_member (endpointTwo_given k f hf) hm)

theorem distinct48 : (GreenAPWindow.placements ++ placements).Nodup := by decide +kernel

end GreenAPEndpoint
#print axioms GreenAPEndpoint.shifted_APs
#print axioms GreenAPEndpoint.endpointTwo_given
#print axioms GreenAPEndpoint.signed_given
#print axioms GreenAPEndpoint.distinct48
