import TwelveSingletonForward00
import TwelveSingletonForward01
import TwelveSingletonForward02
import TwelveSingletonForward03
import TwelveSingletonForward04
import TwelveSingletonForward05
import TwelveSingletonForward06
import TwelveSingletonForward07
import TwelveSingletonForward08
import TwelveSingletonForward09
import TwelveSingletonForward10
import TwelveSingletonForward11
import TwelveSingletonForward12
import TwelveSingletonForward13
import TwelveSingletonForward14
import TwelveSingletonForward15

namespace Erdos132.TwelveSingleton

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem forwardChecked : inputs.all (cardCheck index)=true := by
  simp only [inputs,List.all_append,forwardPage00,forwardPage01,forwardPage02,forwardPage03,forwardPage04,forwardPage05,forwardPage06,forwardPage07,forwardPage08,forwardPage09,forwardPage10,forwardPage11,forwardPage12,forwardPage13,forwardPage14,forwardPage15,Bool.and_self]

theorem all_861_faces {c : Card} (hc : c∈inputs) {i : Nat} (hi : i<7) :
    let b := index.lookup (routeKey (face c i))
    b.core=face c i ∧ profile c i∈b.profiles := face_binding forwardChecked hc hi

theorem all_profile_origins (k : Nat) {o : Origin} (seen : o∈(index.lookup k).origins) :
    let c := inputs.getD o.card default
    o.card<inputs.length ∧ o.omit<7 ∧ face c o.omit=(index.lookup k).core ∧ profile c o.omit=o.marks :=
  origin_binding reverseChecked k seen

theorem every_compatible_distinct_join {c d : Card} (hc : c∈inputs) (hd : d∈inputs)
    {i j : Nat} (hi : i<7) (hj : j<7) (same : face c i=face d j) (different : profile c i≠profile d j) :
    rareCount (face c i) (profile c i) (profile d j)=4 :=
  (compatible_data forwardChecked reverseChecked hc hd hi hj same different).2.2

theorem catalogue_counts : inputs.length=123 ∧ inputs.length*7=861 ∧ index.stats=⟨450,861,1305,444⟩ := by
  refine ⟨source_size,?_,exactStats⟩
  rw [source_size]

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.all_861_faces
#print axioms Erdos132.TwelveSingleton.all_profile_origins
#print axioms Erdos132.TwelveSingleton.every_compatible_distinct_join
#print axioms Erdos132.TwelveSingleton.catalogue_counts
