module
public import ActiveExteriorBound
public import ExteriorClassBalance
public import ExteriorIncidenceCounts
public section
namespace Erdos552.ExteriorGraph

/-- A nonempty C4-free host family of whole leave squares with two exterior
neighbors per marked vertex cannot have common host degree five or seven.
There are no size bounds on the given host or on the selected family. -/
theorem host_degree_five_or_seven_impossible {p s q : Nat} (F : Family p s q)
    (nonempty : 0<p) (degrees : q=2 ∨ q=4) : False := by
  have parameters := low_family_parameters F nonempty degrees
  have upper : p≤q*(q+1)/2+1 := by
    rcases parameters with ⟨rfl,_,h⟩|⟨rfl,_,h⟩ <;> omega
  have diagonal := principal_diagonal_bound F nonempty
  have cap := low_core_degree_cap F degrees upper diagonal
  let c : ExteriorIncidence.Counts q p s :=
    ⟨weightCount F,six_class_mass F cap,six_class_size F cap,class_inactive F,class_paired F⟩
  rcases parameters with ⟨rfl,lo,hi⟩ | ⟨rfl,_,_⟩
  · obtain ⟨rfl,classes⟩ := ExteriorIncidence.two_quotient p s c lo hi
    exact triangle_histogram_excluded F classes
  · by_cases six : p=6
    · subst p
      exact six_squares_four_impossible F
    · exact ExteriorIncidence.four_quotient p s c (principal_positive F nonempty) diagonal (fun e => (six e).elim)

end Erdos552.ExteriorGraph
#print axioms Erdos552.ExteriorGraph.host_degree_five_or_seven_impossible
