import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TwentyCensusExact
import FleetResearch.W23.A401119.ArchiveComplete24
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def joint120Seeds : Finset ℕ := {1172811214574,2365587314,827737456454}

def joint120Residues : Finset ℕ := joint120Seeds.biUnion (fun s =>
  (Finset.range 120).image (fun k => (2^k*s)%1172811214575))

theorem joint120_of_projected_orbits {n d r : ℕ} (hn : 0<n) (h20 : 20∣n) (h24 : 24∣n)
    (hc : Nat.gcd d (2^n-1)=1) (hr : r∈joint120Seeds)
    (ha : orbit 20 (d%1048575)=orbit 20 r) (hb : orbit 24 (d%16777215)=orbit 24 r) :
    d%1172811214575∈joint120Residues ∧
    ∃ e∈orbit n d, Nat.ModEq 1172811214575 e r := by
  have hgr : Nat.gcd 15 r=1 := by
    simp only [joint120Seeds,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> decide
  have phase (t : ℕ) (ht : 0<t) (h : orbit t (d%(2^t-1))=orbit t r) :
      ∃ i : ℕ, Nat.ModEq (2^t-1) (2^i*r) d := by
    have hx : d%(2^t-1)∈orbit t r := by
      rw [←h]
      apply Finset.mem_image.mpr
      exact ⟨0,Finset.mem_range.mpr ht,by simp⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := phase 20 (by decide) ha
  obtain ⟨j,hj⟩ := phase 24 (by decide) hb
  obtain ⟨k,hk,hm⟩ := simultaneous_seed_index (t:=20) (u:=24) (d:=r) (r:=d)
    (by decide) (by decide) (by change Nat.gcd 15 r=1; exact hgr) hi hj
  constructor
  · apply Finset.mem_biUnion.mpr
    refine ⟨r,hr,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ?_,?_⟩⟩
    · exact hk
    · exact hm
  · exact simultaneous_seed_rotation (t:=20) (u:=24) (by decide) (by decide) hn h20 h24 hc ha hb

theorem admissible_mod_lcm_twenty_twentyfour {n d : ℕ} (hn : 0<n) (h120 : 120∣n)
    (hd : d∈(Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%1172811214575∈joint120Residues ∧
      ∃ e∈orbit n d, ∃ r∈joint120Seeds, Nat.ModEq 1172811214575 e r := by
  have h20 : 20∣n := (by decide : 20∣120).trans h120
  have h24 : 24∣n := (by decide : 24∣120).trans h120
  have h2 := even_subfield_admissible_residue (t:=20) (by decide) hn (by decide) h20 hd
  have h4 := even_subfield_admissible_residue (t:=24) (by decide) hn (by decide) h24 hd
  have p := twenty_direct_residue_restrictions h2
  have h := twenty_pointwise_from_verified_classes h2 p.1 p.2 twenty_all_direct_reference_exclusions
  have z := archived24_direct_admissible_orbit archived24_full_kernel_replay h4
  have hc := (Finset.mem_filter.mp hd).2.1
  have go (s r : ℕ) (hs : orbit 20 (d%1048575)=orbit 20 s) (hr : r∈joint120Seeds)
      (p : orbit 20 s=orbit 20 r) (q : orbit 24 16777214=orbit 24 r) :
      d%1172811214575∈joint120Residues ∧
        ∃ e∈orbit n d, ∃ v∈joint120Seeds, Nat.ModEq 1172811214575 e v := by
    obtain ⟨hy,e,he,hm⟩ := joint120_of_projected_orbits hn h20 h24 hc hr (hs.trans p) (z.trans q)
    exact ⟨hy,e,he,r,hr,hm⟩
  simp only [twentySurvivingOrbits,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h
  · exact go 983039 1172811214574 h (by decide) (by decide +kernel) (by decide +kernel)
  · exact go 1057 2365587314 h (by decide) (by decide +kernel) (by decide +kernel)
  · exact go 370027 827737456454 h (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem joint120_residue_count : joint120Residues.card=360 := by decide +kernel

theorem joint120_residue_proportion :
    Nat.totient 1172811214575=1105920000*joint120Residues.card := by
  rw [joint120_residue_count]
  calc
    Nat.totient 1172811214575 = Nat.totient 9*Nat.totient 25*Nat.totient 7*Nat.totient 11*Nat.totient 13*Nat.totient 17*Nat.totient 31*Nat.totient 41*Nat.totient 241 := by
      rw [show 1172811214575=4866436575*241 by decide,Nat.totient_mul (by decide : Nat.Coprime 4866436575 241),
        show 4866436575=118693575*41 by decide,Nat.totient_mul (by decide : Nat.Coprime 118693575 41),
        show 118693575=3828825*31 by decide,Nat.totient_mul (by decide : Nat.Coprime 3828825 31),
        show 3828825=225225*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 225225 17),
        show 225225=17325*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 17325 13),
        show 17325=1575*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 1575 11),
        show 1575=225*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 225 7),
        show 225=9*25 by decide,Nat.totient_mul (by decide : Nat.Coprime 9 25)]
    _ = _ := by decide +kernel

end MathFleet.W23.A401119
