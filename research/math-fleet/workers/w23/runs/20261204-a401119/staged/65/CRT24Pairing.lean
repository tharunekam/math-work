import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CRT24Lifts
import Mathlib

/-! Small prime-coordinate inverse pairing for the degree-24 normalized unit
lifts. Every displayed equality is checked with ordinary kernel reduction. -/

namespace MathFleet.W23.A401119

def crt24Inverse241 (r : ℕ) : ℕ :=
  ([0, 1, 121, 161, 181, 193, 201, 69, 211, 134, 217, 22, 221, 204, 155, 225, 226, 156, 67, 203, 229, 23, 11, 21, 231, 135, 102, 125, 198, 133, 233, 70, 113, 168, 78, 62, 154, 228, 222, 68, 235, 194, 132, 213, 126, 75, 131, 200, 236, 182, 188, 52, 51, 191, 183, 149, 99, 148, 187, 192, 237, 162, 35, 88, 177, 89, 84, 18, 39, 7, 31, 129, 77, 208, 114, 45, 111, 72, 34, 180, 238, 122, 97, 151, 66, 224, 227, 205, 63, 65, 158, 98, 186, 184, 100, 137, 118, 82, 91, 56, 94, 105, 26, 117, 146, 101, 216, 232, 212, 199, 195, 76, 170, 32, 74, 197, 214, 103, 96, 160, 239, 2, 81, 145, 138, 27, 44, 167, 209, 71, 165, 46, 42, 29, 9, 25, 140, 95, 124, 215, 136, 147, 185, 150, 159, 123, 104, 141, 57, 55, 143, 83, 176, 178, 36, 14, 17, 175, 90, 144, 119, 3, 61, 207, 169, 130, 196, 127, 33, 164, 112, 210, 234, 202, 223, 157, 152, 64, 153, 206, 79, 4, 49, 54, 93, 142, 92, 58, 50, 190, 189, 53, 59, 5, 41, 110, 166, 115, 28, 109, 47, 6, 173, 19, 13, 87, 179, 163, 73, 128, 171, 8, 108, 43, 116, 139, 106, 10, 220, 230, 218, 12, 38, 174, 85, 15, 16, 86, 37, 20, 219, 24, 107, 30, 172, 40, 48, 60, 80, 120, 240] : List ℕ).getD r 0

def crt24Partner (d : ℕ) : ℕ :=
  let s := d % 69615
  let t := if s = 49724 then 39779 else if s = 39779 then 49724 else 69614
  let u := crt24Inverse241 (d % 241)
  t + 69615 * (((u + 241 - t % 241) * 163) % 241)

def crt24PartnerValid (d : ℕ) : Prop :=
  crt24Partner d < 16777215 ∧ crt24Partner d % 69615 ∈ crt24Seeds ∧
    Nat.Coprime (crt24Partner d) 16777215 ∧ (d * crt24Partner d) % 16777215 = 1 ∧
    crt24Partner (crt24Partner d) = d

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem crt24_partner_table :
    crt24NormalizedUnits.filter (fun d =>
      crt24Partner d < 16777215 ∧ crt24Partner d % 69615 ∈ crt24Seeds ∧
      Nat.Coprime (crt24Partner d) 16777215 ∧ (d * crt24Partner d) % 16777215 = 1 ∧
      crt24Partner (crt24Partner d) = d) = crt24NormalizedUnits := by
  let check (s j : ℕ) := decide (Nat.Coprime (s+69615*j) 16777215 →
    let d := s+69615*j
    crt24Partner d < 16777215 ∧ crt24Partner d % 69615 ∈ crt24Seeds ∧
      Nat.Coprime (crt24Partner d) 16777215 ∧ (d*crt24Partner d)%16777215=1 ∧
      crt24Partner (crt24Partner d)=d)
  have tab : ([69614,49724,39779] : List ℕ).all
      (fun s => (List.range 241).all (check s)) = true := by decide +kernel
  apply Finset.filter_eq_self.mpr
  intro d hd
  obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hd
  have hrow {s : ℕ} (hs : s∈([69614,49724,39779] : List ℕ))
      (hx : d∈crt24OneLifts s) : crt24PartnerValid d := by
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hx
    change s+69615*j=d at he
    subst d
    have h1 := List.all_eq_true.mp tab s hs
    have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr (Finset.mem_range.mp hj))
    exact (of_decide_eq_true h2) hc
  rcases Finset.mem_disjUnion.mp hl with h|h
  · exact hrow (by decide : 69614∈([69614,49724,39779] : List ℕ)) h
  · rcases Finset.mem_disjUnion.mp h with h|h
    · exact hrow (by decide : 49724∈([69614,49724,39779] : List ℕ)) h
    · exact hrow (by decide : 39779∈([69614,49724,39779] : List ℕ)) h

theorem crt24_partner_valid {d : ℕ} (hd : d ∈ crt24NormalizedUnits) : crt24PartnerValid d := by
  have h := hd
  rw [← crt24_partner_table] at h
  exact (Finset.mem_filter.mp h).2

def crt24PairRepresentatives : Finset ℕ :=
  crt24NormalizedUnits.filter (fun d => d ≤ crt24Partner d)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem crt24_pair_representative_card : crt24PairRepresentatives.card = 361 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem crt24_self_partners :
    crt24NormalizedUnits.filter (fun d => crt24Partner d = d) = {5917274, 16777214} := by
  decide +kernel

theorem crt24_pair_covers {d : ℕ} (hd : d ∈ crt24NormalizedUnits) :
    ∃ r ∈ crt24PairRepresentatives, d = r ∨ (d * r) % 16777215 = 1 := by
  obtain ⟨hr, hs, hc, hprod, hinv⟩ := crt24_partner_valid hd
  by_cases hle : d ≤ crt24Partner d
  · exact ⟨d, Finset.mem_filter.mpr ⟨hd, hle⟩, Or.inl rfl⟩
  · refine ⟨crt24Partner d, Finset.mem_filter.mpr
      ⟨crt24_mem_normalized_units hr hc hs, ?_⟩, Or.inr hprod⟩
    rw [hinv]
    omega

end MathFleet.W23.A401119
