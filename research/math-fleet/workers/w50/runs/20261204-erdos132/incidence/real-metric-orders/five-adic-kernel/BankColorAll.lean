import BankColorPage00
import BankColorPage01
import BankColorPage02
import BankColorPage03
import BankColorPage04
import BankColorPage05
import BankColorPage06
import BankColorPage07
import BankColorPage08
import BankColorPage09
import BankColorPage10
import BankColorPage11
import BankColorPage12
import BankColorPage13
import BankColorPage14
import BankColorPage15
import BankColorPage16
import BankColorPage17
import BankColorPage18
import BankColorPage19
import BankColorPage20
import BankColorPage21
import BankColorPage22
import BankColorPage23
import BankColorPage24
import BankColorPage25
import BankColorPage26
import BankColorPage27
import BankColorPage28
import BankColorPage29
import BankColorPage30
import BankColorPage31
import BankColorPage32
import BankColorPage33
import BankColorPage34
import BankColorPage35
import BankColorPage36
import BankColorPage37
import BankColorPage38
import BankColorPage39

namespace Erdos132.FiveAdicRingCertificate

def allRows : List Paint :=
  BankColorPage00.rows ++
  BankColorPage01.rows ++
  BankColorPage02.rows ++
  BankColorPage03.rows ++
  BankColorPage04.rows ++
  BankColorPage05.rows ++
  BankColorPage06.rows ++
  BankColorPage07.rows ++
  BankColorPage08.rows ++
  BankColorPage09.rows ++
  BankColorPage10.rows ++
  BankColorPage11.rows ++
  BankColorPage12.rows ++
  BankColorPage13.rows ++
  BankColorPage14.rows ++
  BankColorPage15.rows ++
  BankColorPage16.rows ++
  BankColorPage17.rows ++
  BankColorPage18.rows ++
  BankColorPage19.rows ++
  BankColorPage20.rows ++
  BankColorPage21.rows ++
  BankColorPage22.rows ++
  BankColorPage23.rows ++
  BankColorPage24.rows ++
  BankColorPage25.rows ++
  BankColorPage26.rows ++
  BankColorPage27.rows ++
  BankColorPage28.rows ++
  BankColorPage29.rows ++
  BankColorPage30.rows ++
  BankColorPage31.rows ++
  BankColorPage32.rows ++
  BankColorPage33.rows ++
  BankColorPage34.rows ++
  BankColorPage35.rows ++
  BankColorPage36.rows ++
  BankColorPage37.rows ++
  BankColorPage38.rows ++
  BankColorPage39.rows

set_option maxRecDepth 1000000 in
theorem rows_checked : allRows.all check = true := by
  simp only [allRows,List.all_append,BankColorPage00.checked,BankColorPage01.checked,BankColorPage02.checked,BankColorPage03.checked,BankColorPage04.checked,BankColorPage05.checked,BankColorPage06.checked,BankColorPage07.checked,BankColorPage08.checked,BankColorPage09.checked,BankColorPage10.checked,BankColorPage11.checked,BankColorPage12.checked,BankColorPage13.checked,BankColorPage14.checked,BankColorPage15.checked,BankColorPage16.checked,BankColorPage17.checked,BankColorPage18.checked,BankColorPage19.checked,BankColorPage20.checked,BankColorPage21.checked,BankColorPage22.checked,BankColorPage23.checked,BankColorPage24.checked,BankColorPage25.checked,BankColorPage26.checked,BankColorPage27.checked,BankColorPage28.checked,BankColorPage29.checked,BankColorPage30.checked,BankColorPage31.checked,BankColorPage32.checked,BankColorPage33.checked,BankColorPage34.checked,BankColorPage35.checked,BankColorPage36.checked,BankColorPage37.checked,BankColorPage38.checked,BankColorPage39.checked,Bool.and_self]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem covers_profiles :
    allRows.map Paint.palette = portfolios 2 3 ++ portfolios 3 2 := by
  decide +kernel

/-- All 1,000 padded portfolios in the two asymmetric early ring charts
exclude nineteen distinct lifted sites with both normalized anchors. -/
theorem bound (mask : ℕ) (profile : mask ∈ portfolios 2 3 ++ portfolios 3 2)
    (s : Finset Site) (zero : 0 ∈ s) (one : 1 ∈ s)
    (compatible : Erdos132.LiftCliqueCertificate.Compatible (edge mask) s) :
    s.card ≤ 18 := by
  rw [← covers_profiles] at profile
  obtain ⟨row,member,eq⟩ := List.mem_map.mp profile
  subst mask
  exact card_of_checked row (List.all_eq_true.mp rows_checked row member) s zero one compatible

#print axioms rows_checked
#print axioms covers_profiles
#print axioms bound
end Erdos132.FiveAdicRingCertificate
