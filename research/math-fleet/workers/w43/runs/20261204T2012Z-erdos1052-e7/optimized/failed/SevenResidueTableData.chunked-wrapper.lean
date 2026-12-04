import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/-!
Finite integer coefficient certificate for the modulus-1155 path potential.
Derived from the frozen exact rational table in residue_potentials.json,
SHA256 6c4380fb1158ba397d7a7fab52eed0f29eadea6b9b19de2fab61b4003b610714.
This verifies finite arithmetic only. Prime-path and search-checker integration
are separate mathematical obligations, not asserted by this data module.
-/

namespace SevenResidueTableData

def modulus : Nat := 1155
def cutoff : Nat := 16
def denominator : Nat := 348364800

def chunk_0 : List Nat := [
  0, 348364800, 62850816, 0, 71652000, 0, 0, 0, 137151630, 0, 0,
  0, 0, 53739000, 0, 0, 274303260, 104227200, 0, 280143360, 0, 0,
  0, 81534600, 0, 0, 107478000, 0, 0, 81307800, 0, 200234160, 106085700,
  0, 208454400, 0, 0, 211901760, 104696550, 0, 0, 107478000, 0, 81534600,
  0, 0, 70421400, 75720960, 0, 0, 0, 0, 214956000, 169419600, 0]

def chunk_1 : List Nat := [
  0, 0, 0, 81534600, 75511800, 0, 52101630, 139935600, 0, 212171400, 0,
  0, 68535936, 172141200, 0, 0, 104753600, 0, 75433680, 71652000, 0, 209393100,
  0, 0, 281685600, 0, 0, 214956000, 174182400, 0, 0, 62850816, 0,
  0, 87091200, 0, 0, 140842800, 0, 82753650, 0, 0, 208454400, 0,
  0, 0, 104328000, 0, 81534600, 62985600, 0, 338839200, 65318400, 0, 84777840]

def chunk_2 : List Nat := [
  0, 0, 0, 81534600, 0, 0, 107478000, 0, 52386600, 0, 0,
  0, 104203260, 0, 279871200, 0, 0, 75978000, 81522000, 0, 0, 107323650,
  0, 0, 63005040, 0, 344282400, 140842800, 0, 195955200, 0, 0, 209507200,
  0, 0, 0, 63005040, 0, 81534600, 86713200, 0, 70421400, 140842800, 0,
  0, 0, 0, 214956000, 173048400, 0, 0, 0, 0, 81534600, 75510225]

def chunk_3 : List Nat := [
  0, 348364800, 137355750, 0, 272160000, 0, 0, 68535936, 139444200, 0, 0,
  0, 0, 53739000, 71517600, 0, 209393100, 0, 0, 281685600, 0, 0,
  0, 165507300, 0, 0, 43545600, 0, 68535936, 80922240, 0, 0, 105953400,
  0, 281685600, 0, 0, 208656000, 0, 0, 0, 104706000, 0, 81534600,
  0, 0, 329313600, 75978000, 0, 71649900, 0, 0, 0, 169555680, 0]

def chunk_4 : List Nat := [
  0, 107478000, 0, 53739000, 0, 0, 70421400, 104224680, 0, 212171400, 0,
  0, 214956000, 62850816, 0, 0, 104773200, 0, 0, 71652000, 0, 348364800,
  0, 0, 208406520, 0, 0, 211377600, 104239800, 0, 0, 100529100, 0,
  0, 87091200, 0, 70421400, 140842800, 0, 0, 0, 0, 214647300, 97977600,
  0, 0, 0, 0, 81534600, 74783520, 0, 339746400, 140071680, 0, 281685600]

def chunk_5 : List Nat := [
  0, 0, 43545600, 81534600, 0, 0, 105950880, 0, 70648200, 71652000, 0,
  0, 0, 0, 281685600, 0, 0, 75720960, 155675520, 0, 0, 43545600,
  0, 70723800, 43545600, 0, 0, 140842800, 0, 281685600, 0, 0, 209546400,
  0, 0, 0, 63005040, 0, 81534600, 62309520, 0, 346096800, 74390400, 0,
  0, 0, 0, 0, 173161800, 0, 0, 107478000, 0, 53739000, 0]

def chunk_6 : List Nat := [
  0, 348364800, 104227200, 0, 274711500, 0, 0, 195955200, 69468840, 0, 0,
  0, 0, 0, 87091200, 0, 278888400, 140842800, 0, 207884880, 0, 0,
  0, 104696550, 0, 0, 107478000, 0, 80955000, 80740800, 0, 70421400, 106021440,
  0, 0, 0, 0, 214949700, 174182400, 0, 0, 0, 0, 81534600,
  0, 0, 331014600, 63005040, 0, 281515500, 0, 0, 68535936, 169873200, 0]

def chunk_7 : List Nat := [
  0, 105950880, 0, 75433680, 71652000, 0, 70421400, 0, 0, 211906800, 0,
  0, 214956000, 171914400, 0, 0, 62850816, 0, 68947200, 71652000, 0, 0,
  0, 0, 281685600, 0, 0, 209412000, 0, 0, 0, 100336320, 0,
  0, 56040768, 0, 310262400, 75978000, 0, 82753650, 0, 0, 0, 104600160,
  0, 0, 107470800, 0, 53739000, 0, 0, 339111360, 104227200, 0, 280143360]

def chunk_8 : List Nat := [
  0, 0, 214956000, 81534600, 0, 0, 107478000, 0, 0, 86410800, 0,
  0, 140842800, 0, 208449360, 0, 0, 75978000, 100336320, 0, 0, 107276400,
  0, 81534600, 62850816, 0, 70377300, 140842800, 0, 0, 0, 0, 209546400,
  0, 0, 0, 0, 0, 81534600, 74390400, 0, 346323600, 140071680, 0,
  0, 0, 0, 68448240, 173161800, 0, 0, 105950880, 0, 74390400, 71652000]

def chunk_9 : List Nat := [
  0, 208479600, 0, 0, 274369200, 0, 0, 201058200, 139391280, 0, 0,
  0, 0, 52974810, 87091200, 0, 0, 140842800, 0, 281685600, 0, 0,
  0, 0, 0, 0, 104753600, 0, 80925600, 63005040, 0, 195955200, 75978000,
  0, 86070600, 0, 0, 0, 174182400, 0, 0, 107478000, 0, 50092875,
  0, 0, 331014600, 75524400, 0, 280143360, 0, 0, 214956000, 81534600, 0]

def chunk_10 : List Nat := [
  0, 107478000, 0, 0, 85548960, 0, 70035840, 140842800, 0, 208454400, 0,
  0, 211901760, 97977600, 0, 0, 104459040, 0, 81518400, 69848800, 0, 70421400,
  0, 0, 0, 0, 0, 214956000, 174182400, 0, 0, 0, 0,
  0, 75511800, 0, 311351040, 140071680, 0, 86751000, 0, 0, 68535936, 100117080,
  0, 0, 105950880, 0, 75428640, 71649900, 0, 209393100, 0, 0, 281685600]

def chunk_11 : List Nat := [
  0, 0, 214956000, 63005040, 0, 0, 62309520, 0, 70723800, 86335200, 0,
  0, 140842800, 0, 281685600, 0, 0, 43545600, 0, 0, 0, 104227200,
  0, 81534600, 63005040, 0, 343602000, 75978000, 0, 69639360, 0, 0, 0,
  0, 0, 0, 43545600, 0, 53661825, 0, 0, 346323600, 97977600, 0,
  0, 0, 0, 214956000, 81534600, 0, 0, 107478000, 0, 0, 87091200]

def chunk_12 : List Nat := [
  0, 348364800, 136080000, 0, 208454400, 0, 0, 201058200, 104696550, 0, 0,
  0, 0, 43545600, 87091200, 0, 52976700, 140842800, 0, 0, 0, 0,
  0, 164656800, 0, 0, 0, 0, 80740800, 75511800, 0, 209393100, 106085700,
  0, 281685600, 0, 0, 67404960, 174182400, 0, 0, 105688800, 0, 75384960,
  0, 0, 209393100, 0, 0, 281509200, 0, 0, 214956000, 169873200, 0]

def chunk_13 : List Nat := [
  0, 56054880, 0, 70723800, 85654800, 0, 0, 140842800, 0, 212042880, 0,
  0, 209546400, 0, 0, 0, 104773200, 0, 81522000, 63005040, 0, 348364800,
  0, 0, 86580900, 0, 0, 0, 174182400, 0, 0, 97977600, 0,
  0, 0, 0, 313664400, 103942440, 0, 86751000, 0, 0, 214666200, 81534600,
  0, 0, 107474850, 0, 0, 84199500, 0, 339746400, 140757750, 0, 208454400]

def chunk_14 : List Nat := [
  0, 0, 211901760, 75433680, 0, 0, 107478000, 0, 70680960, 86297400, 0,
  0, 140842800, 0, 0, 0, 0, 75448800, 155131200, 0, 0, 0,
  0, 81534600, 63005040, 0, 343828800, 140071680, 0, 281685600, 0, 0, 65318400,
  0, 0, 0, 63005040, 0, 75433680, 68535936, 0, 209374200, 0, 0,
  0, 0, 0, 214956000, 173161800, 0, 0, 62823600, 0, 70459200, 87091200]

def chunk_15 : List Nat := [
  0, 0, 137184600, 0, 274711500, 0, 0, 200672640, 0, 0, 0,
  0, 0, 52376800, 63005040, 0, 272160000, 75978000, 0, 87091200, 0, 0,
  0, 165507300, 0, 0, 107478000, 0, 53739000, 0, 0, 209200320, 104227200,
  0, 280143360, 0, 0, 214941600, 81534600, 0, 0, 107478000, 0, 0,
  0, 0, 329857920, 68448240, 0, 208454400, 0, 0, 211899240, 104696550, 0]

def chunk_16 : List Nat := [
  0, 107478000, 0, 81534600, 85503600, 0, 70421400, 140842800, 0, 0, 0,
  0, 214956000, 171801000, 0, 0, 0, 0, 81522000, 70633920, 0, 348364800,
  0, 0, 281685600, 0, 0, 68532480, 174182400, 0, 0, 100529100, 0,
  0, 71652000, 0, 200672640, 0, 0, 86713200, 0, 0, 214552800, 104696550,
  0, 0, 62850816, 0, 70648200, 84199500, 0, 0, 140754600, 0, 281685600]

def chunk_17 : List Nat := [
  0, 0, 209546400, 0, 0, 0, 104773200, 0, 70723800, 63005040, 0,
  0, 75521600, 0, 87091200, 0, 0, 0, 156832200, 0, 0, 107333100,
  0, 53737425, 0, 0, 344282400, 104227200, 0, 280143360, 0, 0, 209522880,
  0, 0, 0, 43545600, 0, 0, 86751000, 0, 346323600, 140842800, 0,
  0, 0, 0, 211901760, 104687100, 0, 0, 107478000, 0, 81534600, 87091200]

def chunk_18 : List Nat := [
  0, 68592300, 137355750, 0, 0, 0, 0, 200371500, 136080000, 0, 0,
  0, 0, 53739000, 75434625, 0, 278782560, 140071680, 0, 281685600, 0, 0,
  0, 164928960, 0, 0, 105949620, 0, 75433680, 69639360, 0, 209393100, 0,
  0, 281685600, 0, 0, 214949700, 174182400, 0, 0, 62850816, 0, 70723800,
  0, 0, 0, 75978000, 0, 281458800, 0, 0, 209507200, 0, 0]

def chunk_19 : List Nat := [
  0, 104773200, 0, 81534600, 43545600, 0, 43545600, 75978000, 0, 78416100, 0,
  0, 0, 172141200, 0, 0, 104761440, 0, 43545600, 0, 0, 348364800,
  0, 0, 280143360, 0, 0, 214956000, 80740800, 0, 0, 100185750, 0,
  0, 87091200, 0, 313588800, 140842800, 0, 82464480, 0, 0, 211901760, 104696550,
  0, 0, 107474850, 0, 81534600, 83916000, 0, 43545600, 140729400, 0, 0]

def chunk_20 : List Nat := [
  0, 0, 214956000, 70723800, 0, 0, 0, 0, 69468840, 75511800, 0,
  0, 140071680, 0, 281685600, 0, 0, 68535936, 156794400, 0, 0, 105950880,
  0, 75433680, 43545600, 0, 195955200, 0, 0, 281685600, 0, 0, 208918080,
  0, 0, 0, 62850816, 0, 70723800, 86751000, 0, 0, 140842800, 0,
  0, 0, 0, 209546400, 0, 0, 0, 104773200, 0, 81534600, 43545600]

def chunk : Nat → List Nat
  | 0 => chunk_0
  | 1 => chunk_1
  | 2 => chunk_2
  | 3 => chunk_3
  | 4 => chunk_4
  | 5 => chunk_5
  | 6 => chunk_6
  | 7 => chunk_7
  | 8 => chunk_8
  | 9 => chunk_9
  | 10 => chunk_10
  | 11 => chunk_11
  | 12 => chunk_12
  | 13 => chunk_13
  | 14 => chunk_14
  | 15 => chunk_15
  | 16 => chunk_16
  | 17 => chunk_17
  | 18 => chunk_18
  | 19 => chunk_19
  | 20 => chunk_20
  | _ => []

def numerator (r : Nat) : Nat := (chunk (r / 55)).getD (r % 55) 0

def unit (r : Nat) : Bool := Nat.gcd r modulus == 1

def successor (r m : Nat) : Nat := (m * r + (modulus - 1)) % modulus

def edgeGuard (r m : Nat) : Bool :=
  if m < 2 || m % 2 != 0 then true
  else !unit (successor r m) ||
    decide (denominator + numerator (successor r m) ≤ m * numerator r)

def rowGuard (r : Nat) : Bool :=
  if unit r then
    decide (2 * denominator ≤ cutoff * numerator r) &&
    decide (numerator r ≤ denominator) &&
    (List.range cutoff).all (edgeGuard r)
  else decide (numerator r = 0)

def tableCheck : Bool :=
  (List.range 21).all (fun b => decide ((chunk b).length = 55)) && (List.range modulus).all rowGuard

def blockCheck (b : Nat) : Bool :=
  (List.range 55).all (fun i => rowGuard (55 * b + i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_0_checked : blockCheck 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_1_checked : blockCheck 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_2_checked : blockCheck 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_3_checked : blockCheck 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_4_checked : blockCheck 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_5_checked : blockCheck 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_6_checked : blockCheck 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_7_checked : blockCheck 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_8_checked : blockCheck 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_9_checked : blockCheck 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_10_checked : blockCheck 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_11_checked : blockCheck 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_12_checked : blockCheck 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_13_checked : blockCheck 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_14_checked : blockCheck 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_15_checked : blockCheck 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_16_checked : blockCheck 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_17_checked : blockCheck 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_18_checked : blockCheck 18 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_19_checked : blockCheck 19 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem block_20_checked : blockCheck 20 = true := by decide +kernel

theorem block_checked (b : Nat) (hb : b < 21) : blockCheck b = true := by
  by_cases h0 : b = 0
  · exact h0 ▸ block_0_checked
  by_cases h1 : b = 1
  · exact h1 ▸ block_1_checked
  by_cases h2 : b = 2
  · exact h2 ▸ block_2_checked
  by_cases h3 : b = 3
  · exact h3 ▸ block_3_checked
  by_cases h4 : b = 4
  · exact h4 ▸ block_4_checked
  by_cases h5 : b = 5
  · exact h5 ▸ block_5_checked
  by_cases h6 : b = 6
  · exact h6 ▸ block_6_checked
  by_cases h7 : b = 7
  · exact h7 ▸ block_7_checked
  by_cases h8 : b = 8
  · exact h8 ▸ block_8_checked
  by_cases h9 : b = 9
  · exact h9 ▸ block_9_checked
  by_cases h10 : b = 10
  · exact h10 ▸ block_10_checked
  by_cases h11 : b = 11
  · exact h11 ▸ block_11_checked
  by_cases h12 : b = 12
  · exact h12 ▸ block_12_checked
  by_cases h13 : b = 13
  · exact h13 ▸ block_13_checked
  by_cases h14 : b = 14
  · exact h14 ▸ block_14_checked
  by_cases h15 : b = 15
  · exact h15 ▸ block_15_checked
  by_cases h16 : b = 16
  · exact h16 ▸ block_16_checked
  by_cases h17 : b = 17
  · exact h17 ▸ block_17_checked
  by_cases h18 : b = 18
  · exact h18 ▸ block_18_checked
  by_cases h19 : b = 19
  · exact h19 ▸ block_19_checked
  have he : b = 20 := by omega
  exact he ▸ block_20_checked

theorem row_checked (r : Nat) (hr : r < modulus) : rowGuard r = true := by
  have hb : r / 55 < 21 := by unfold modulus at hr; omega
  have hi : r % 55 < 55 := Nat.mod_lt r (by decide)
  have hrow := List.all_eq_true.mp (block_checked (r / 55) hb)
    (r % 55) (List.mem_range.mpr hi)
  have he : 55 * (r / 55) + r % 55 = r := by omega
  simpa only [he] using hrow

theorem table_checked : tableCheck = true := by
  unfold tableCheck
  apply Bool.and_eq_true.mpr
  constructor
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro r hr
    exact row_checked r (List.mem_range.mp hr)

end SevenResidueTableData

#print axioms SevenResidueTableData.table_checked
