import IntegralAnchorTerminal

namespace Erdos132.IntegralAnchor

def mutual (d : Datum) : List Profile → List Coeff
  | [] => []
  | x::xs => xs.map (fun y => distance d x.point y.point) ++ mutual d xs

def Datum.allDistances (d : Datum) (rows : List Profile) : List Coeff :=
  d.lengths ++ rows.flatMap (fun r => d.sites.map (distance d r.point)) ++ mutual d rows

def Datum.fullCount (d : Datum) (rows : List Profile) (j : Nat) : Nat :=
  d.load rows j + (mutual d rows).count (d.lengths.getD j default)

def Datum.rich (d : Datum) (rows : List Profile) : Bool :=
  ((List.range d.lengths.length).any fun i => 17 ≤ d.load rows i) ||
  ((List.range d.lengths.length).any fun i => 17 ≤ d.fullCount rows i) ||
    7 < (d.allDistances rows).eraseDups.length

def Datum.seventeen (d : Datum) : Bool :=
  (List.range d.missing.length).all fun m => (choices (d.group m) 4).all d.rich

theorem large_old_length {d : Datum} (valid : d.seventeen = true) {m : Nat}
    (hm : m<d.missing.length) {rows : List Profile} (sub : rows.Sublist (d.group m))
    (four : rows.length=4) (small : (d.allDistances rows).eraseDups.length ≤ 7) :
    ∃ j<d.lengths.length,17≤d.fullCount rows j := by
  have groupOK := List.all_eq_true.mp valid m (List.mem_range.mpr hm)
  have checked := List.all_eq_true.mp groupOK rows (four ▸ mem_choices sub)
  rcases Bool.or_eq_true.mp checked with popular | many
  · rcases Bool.or_eq_true.mp popular with early | full
    · obtain ⟨j,hj,large⟩ := List.any_eq_true.mp early
      refine ⟨j,List.mem_range.mp hj,?_⟩
      exact (of_decide_eq_true large).trans (Nat.le_add_right _ _)
    · obtain ⟨j,hj,large⟩ := List.any_eq_true.mp full
      exact ⟨j,List.mem_range.mp hj,of_decide_eq_true large⟩
  · have gt : 7 < (d.allDistances rows).eraseDups.length := of_decide_eq_true many
    omega

end Erdos132.IntegralAnchor
#print axioms Erdos132.IntegralAnchor.large_old_length
