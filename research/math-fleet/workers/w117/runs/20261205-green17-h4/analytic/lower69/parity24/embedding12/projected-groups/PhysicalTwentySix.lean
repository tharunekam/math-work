import AllPhysicalBuckets
import AllProfileMaps

namespace Green17Projected.Registry
open Green17Embed12 Green17Embed12.Catalogue

theorem both_original_exclusions (p : List Nat) (mem : p∈profiles) :
    Excluded p ∧ Excluded (mirror p) := every_shape all_physical_buckets p mem

theorem thirteen_on_each_parity (classifies : Covers profiles) (f : Nat → Bool)
    (m : Coloring f) (lastEven : f 276=false) (lastOdd : f 277=false)
    (evenFloor : 12≤Green17Embed12.Catalogue.population (half f 0) 139)
    (oddFloor : 12≤Green17Embed12.Catalogue.population (half f 1) 139) :
    (13≤Green17Embed12.Catalogue.population (half f 0) 139 ∧
     13≤Green17Embed12.Catalogue.population (half f 1) 139) ∧
     26≤Green17Embed12.Catalogue.population f 278 :=
  thirteen_and_twenty_six profiles classifies both_original_exclusions f m
    lastEven lastOdd evenFloor oddFloor

#print axioms both_original_exclusions
#print axioms thirteen_on_each_parity
end Green17Projected.Registry
