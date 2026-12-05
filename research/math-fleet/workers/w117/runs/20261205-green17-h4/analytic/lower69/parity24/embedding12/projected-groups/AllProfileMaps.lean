import PhysicalMap000
import PhysicalMap001
import PhysicalMap002
import PhysicalMap003
import PhysicalMap004
import PhysicalMap005
import PhysicalMap006
import PhysicalMap007
import PhysicalMap008
import PhysicalMap009
import PhysicalMap010
import PhysicalMap011
import PhysicalMap012
import PhysicalMap013
import PhysicalMap014
import PhysicalMap015
import PhysicalMap016
import PhysicalMap017
import PhysicalMap018
import PhysicalMap019
import PhysicalMap020
import PhysicalMap021
import PhysicalMap022
import PhysicalMap023
import PhysicalMap024
import PhysicalMap025
import PhysicalMap026
import PhysicalMap027
import PhysicalMap028
import PhysicalMap029
import PhysicalMap030
import PhysicalMap031
import PhysicalMap032
import PhysicalMap033
import PhysicalMap034
import PhysicalMap035
import PhysicalMap036
import PhysicalMap037
import PhysicalMap038
import PhysicalMap039
import PhysicalMap040
import PhysicalMap041
import PhysicalMap042
import PhysicalMap043
import PhysicalMap044
import PhysicalMap045
import PhysicalMap046
import PhysicalMap047
import PhysicalMap048
import PhysicalMap049
import PhysicalMap050
import PhysicalMap051
import PhysicalMap052
import PhysicalMap053
import PhysicalMap054
import PhysicalMap055
import PhysicalMap056
import PhysicalMap057
import PhysicalMap058
import PhysicalMap059
import PhysicalMap060
import PhysicalMap061
import PhysicalMap062
import PhysicalMap063
import PhysicalMap064
import PhysicalMap065
import PhysicalMap066
import PhysicalMap067
import PhysicalMap068
import PhysicalMap069
import PhysicalMap070
import PhysicalMap071
import PhysicalMap072
import PhysicalMap073
import PhysicalMap074
import PhysicalMap075

namespace Green17Projected.Registry
open Green17Embed12 Green17Embed12.Catalogue
def pages : List (List Entry) := [PhysicalMap000.entries,PhysicalMap001.entries,PhysicalMap002.entries,PhysicalMap003.entries,PhysicalMap004.entries,PhysicalMap005.entries,PhysicalMap006.entries,PhysicalMap007.entries,PhysicalMap008.entries,PhysicalMap009.entries,PhysicalMap010.entries,PhysicalMap011.entries,PhysicalMap012.entries,PhysicalMap013.entries,PhysicalMap014.entries,PhysicalMap015.entries,PhysicalMap016.entries,PhysicalMap017.entries,PhysicalMap018.entries,PhysicalMap019.entries,PhysicalMap020.entries,PhysicalMap021.entries,PhysicalMap022.entries,PhysicalMap023.entries,PhysicalMap024.entries,PhysicalMap025.entries,PhysicalMap026.entries,PhysicalMap027.entries,PhysicalMap028.entries,PhysicalMap029.entries,PhysicalMap030.entries,PhysicalMap031.entries,PhysicalMap032.entries,PhysicalMap033.entries,PhysicalMap034.entries,PhysicalMap035.entries,PhysicalMap036.entries,PhysicalMap037.entries,PhysicalMap038.entries,PhysicalMap039.entries,PhysicalMap040.entries,PhysicalMap041.entries,PhysicalMap042.entries,PhysicalMap043.entries,PhysicalMap044.entries,PhysicalMap045.entries,PhysicalMap046.entries,PhysicalMap047.entries,PhysicalMap048.entries,PhysicalMap049.entries,PhysicalMap050.entries,PhysicalMap051.entries,PhysicalMap052.entries,PhysicalMap053.entries,PhysicalMap054.entries,PhysicalMap055.entries,PhysicalMap056.entries,PhysicalMap057.entries,PhysicalMap058.entries,PhysicalMap059.entries,PhysicalMap060.entries,PhysicalMap061.entries,PhysicalMap062.entries,PhysicalMap063.entries,PhysicalMap064.entries,PhysicalMap065.entries,PhysicalMap066.entries,PhysicalMap067.entries,PhysicalMap068.entries,PhysicalMap069.entries,PhysicalMap070.entries,PhysicalMap071.entries,PhysicalMap072.entries,PhysicalMap073.entries,PhysicalMap074.entries,PhysicalMap075.entries]
def records : List Entry := pages.flatten
def profiles : List (List Nat) := records.map Entry.points

theorem certificates_for_all_records {x : Entry} (mem : x∈records) : checked x=true := by
  obtain ⟨t,page,inside⟩:=List.mem_flatten.mp mem
  simp only [pages,List.mem_cons,List.not_mem_nil,or_false] at page
  rcases page with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.all_eq_true.mp PhysicalMap000.covers x inside
  · exact List.all_eq_true.mp PhysicalMap001.covers x inside
  · exact List.all_eq_true.mp PhysicalMap002.covers x inside
  · exact List.all_eq_true.mp PhysicalMap003.covers x inside
  · exact List.all_eq_true.mp PhysicalMap004.covers x inside
  · exact List.all_eq_true.mp PhysicalMap005.covers x inside
  · exact List.all_eq_true.mp PhysicalMap006.covers x inside
  · exact List.all_eq_true.mp PhysicalMap007.covers x inside
  · exact List.all_eq_true.mp PhysicalMap008.covers x inside
  · exact List.all_eq_true.mp PhysicalMap009.covers x inside
  · exact List.all_eq_true.mp PhysicalMap010.covers x inside
  · exact List.all_eq_true.mp PhysicalMap011.covers x inside
  · exact List.all_eq_true.mp PhysicalMap012.covers x inside
  · exact List.all_eq_true.mp PhysicalMap013.covers x inside
  · exact List.all_eq_true.mp PhysicalMap014.covers x inside
  · exact List.all_eq_true.mp PhysicalMap015.covers x inside
  · exact List.all_eq_true.mp PhysicalMap016.covers x inside
  · exact List.all_eq_true.mp PhysicalMap017.covers x inside
  · exact List.all_eq_true.mp PhysicalMap018.covers x inside
  · exact List.all_eq_true.mp PhysicalMap019.covers x inside
  · exact List.all_eq_true.mp PhysicalMap020.covers x inside
  · exact List.all_eq_true.mp PhysicalMap021.covers x inside
  · exact List.all_eq_true.mp PhysicalMap022.covers x inside
  · exact List.all_eq_true.mp PhysicalMap023.covers x inside
  · exact List.all_eq_true.mp PhysicalMap024.covers x inside
  · exact List.all_eq_true.mp PhysicalMap025.covers x inside
  · exact List.all_eq_true.mp PhysicalMap026.covers x inside
  · exact List.all_eq_true.mp PhysicalMap027.covers x inside
  · exact List.all_eq_true.mp PhysicalMap028.covers x inside
  · exact List.all_eq_true.mp PhysicalMap029.covers x inside
  · exact List.all_eq_true.mp PhysicalMap030.covers x inside
  · exact List.all_eq_true.mp PhysicalMap031.covers x inside
  · exact List.all_eq_true.mp PhysicalMap032.covers x inside
  · exact List.all_eq_true.mp PhysicalMap033.covers x inside
  · exact List.all_eq_true.mp PhysicalMap034.covers x inside
  · exact List.all_eq_true.mp PhysicalMap035.covers x inside
  · exact List.all_eq_true.mp PhysicalMap036.covers x inside
  · exact List.all_eq_true.mp PhysicalMap037.covers x inside
  · exact List.all_eq_true.mp PhysicalMap038.covers x inside
  · exact List.all_eq_true.mp PhysicalMap039.covers x inside
  · exact List.all_eq_true.mp PhysicalMap040.covers x inside
  · exact List.all_eq_true.mp PhysicalMap041.covers x inside
  · exact List.all_eq_true.mp PhysicalMap042.covers x inside
  · exact List.all_eq_true.mp PhysicalMap043.covers x inside
  · exact List.all_eq_true.mp PhysicalMap044.covers x inside
  · exact List.all_eq_true.mp PhysicalMap045.covers x inside
  · exact List.all_eq_true.mp PhysicalMap046.covers x inside
  · exact List.all_eq_true.mp PhysicalMap047.covers x inside
  · exact List.all_eq_true.mp PhysicalMap048.covers x inside
  · exact List.all_eq_true.mp PhysicalMap049.covers x inside
  · exact List.all_eq_true.mp PhysicalMap050.covers x inside
  · exact List.all_eq_true.mp PhysicalMap051.covers x inside
  · exact List.all_eq_true.mp PhysicalMap052.covers x inside
  · exact List.all_eq_true.mp PhysicalMap053.covers x inside
  · exact List.all_eq_true.mp PhysicalMap054.covers x inside
  · exact List.all_eq_true.mp PhysicalMap055.covers x inside
  · exact List.all_eq_true.mp PhysicalMap056.covers x inside
  · exact List.all_eq_true.mp PhysicalMap057.covers x inside
  · exact List.all_eq_true.mp PhysicalMap058.covers x inside
  · exact List.all_eq_true.mp PhysicalMap059.covers x inside
  · exact List.all_eq_true.mp PhysicalMap060.covers x inside
  · exact List.all_eq_true.mp PhysicalMap061.covers x inside
  · exact List.all_eq_true.mp PhysicalMap062.covers x inside
  · exact List.all_eq_true.mp PhysicalMap063.covers x inside
  · exact List.all_eq_true.mp PhysicalMap064.covers x inside
  · exact List.all_eq_true.mp PhysicalMap065.covers x inside
  · exact List.all_eq_true.mp PhysicalMap066.covers x inside
  · exact List.all_eq_true.mp PhysicalMap067.covers x inside
  · exact List.all_eq_true.mp PhysicalMap068.covers x inside
  · exact List.all_eq_true.mp PhysicalMap069.covers x inside
  · exact List.all_eq_true.mp PhysicalMap070.covers x inside
  · exact List.all_eq_true.mp PhysicalMap071.covers x inside
  · exact List.all_eq_true.mp PhysicalMap072.covers x inside
  · exact List.all_eq_true.mp PhysicalMap073.covers x inside
  · exact List.all_eq_true.mp PhysicalMap074.covers x inside
  · exact List.all_eq_true.mp PhysicalMap075.covers x inside

theorem every_shape (groups : AllBuckets) (p : List Nat) (mem : p∈profiles) :
    Excluded p ∧ Excluded (mirror p) := by
  obtain ⟨x,h,rfl⟩:=List.mem_map.mp mem
  exact both_of_checked groups (certificates_for_all_records h)

#print axioms certificates_for_all_records
#print axioms every_shape
end Green17Projected.Registry
