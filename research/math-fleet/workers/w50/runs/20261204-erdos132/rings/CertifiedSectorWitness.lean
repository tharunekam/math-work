import SectorActualBudget

namespace Erdos132.CertifiedSectorWitness

open Finset
open Erdos132.PolygonResiduePairs
open Erdos132.PolygonFieldTable (FieldData valid)
open Erdos132.SmallRingWitnessData (Witness)
open Erdos132.SectorActualBudget (blockTotal budget_eq)
open Erdos132.RegularChordOrder (sqChord angle count count_zero chord_strict)
open Erdos132.RegularCyclotomicCosine (zeta)
open Erdos132.WeightedChordWitness (Witnesses)
open scoped Classical

theorem positive_internal {s k : ℕ} {r : ℝ} (hs : 0<s) (hk : 0<k)
    (row : 2*k≤s) (hr : 0<r) : 0 < sqChord s 0 r r k := by
  let lo : Fin (count s 0) := ⟨0,by rw [count_zero]; omega⟩
  let hi : Fin (count s 0) := ⟨k,by rw [count_zero]; omega⟩
  have positive := chord_strict (n:=s) (p:=0) hs (by decide) hr hr (show lo<hi from hk)
  change sqChord s 0 r r 0 < sqChord s 0 r r k at positive
  have zero : sqChord s 0 r r 0=0 := by simp [sqChord,angle] <;> ring
  rwa [zero] at positive

theorem positive_cross (n p j : ℕ) {r : ℝ} (hr : 0<r) (neq : r≠1) :
    0 < sqChord n p r 1 j := by
  have gap := sq_pos_of_ne_zero (sub_ne_zero.mpr neq)
  have phase := mul_nonneg hr.le (sub_nonneg.mpr (Real.cos_le_one (angle n p j)))
  unfold sqChord
  nlinarith only [gap,phase]

/-- Every serialized row has positive weight and a positive real squared chord length.
An order-one internal polygon contributes no rows. -/
theorem sector_live {n m p fixed : ℕ} (hn : 2≤n) (hm : 0<m) (hp : p≤1)
    (df : fixed∣n) (dv : (if fixed=n then m else n)∣n)
    {r : ℝ} (hr : 0<r) (neq : r≠1) {s : Sector} (hit : s∈sectors n m p fixed) :
    ∃ u : ℝ, 0<u ∧ s.magnitude (zeta n) (r:ℂ)=(u:ℂ) ∧ 1≤s.weight := by
  simp only [sectors,List.mem_append,List.mem_map,List.mem_range,or_assoc] at hit
  rcases hit with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨j,hj,rfl⟩
  · have h2 : 2≤fixed := by omega
    refine ⟨_,positive_internal (lt_of_lt_of_le (by decide : 0<2) h2) (Nat.zero_lt_succ i)
      (by omega) zero_lt_one,
      Erdos132.RegularSectorValues.fixed_sector_value h2 (by omega) df (by omega) r,?_⟩
    change 1≤(if 2*(i+1)=fixed then fixed/2 else fixed)
    split <;> omega
  · let s := if fixed=n then m else n
    change i<s/2 at hi
    have h2 : 2≤s := by omega
    refine ⟨_,positive_internal (lt_of_lt_of_le (by decide : 0<2) h2) (Nat.zero_lt_succ i)
      (by omega) hr,
      Erdos132.RegularSectorValues.variable_sector_value h2 (by omega) dv (by omega) r,?_⟩
    change 1≤(if 2*(i+1)=s then s/2 else s)
    split <;> omega
  · refine ⟨_,positive_cross n p j hr neq,
      Erdos132.RegularSectorValues.cross_sector_value hn hp (by omega) r,?_⟩
    change 1≤(if 2*j+p=0 ∨ 2*j+p=n then m else 2*m)
    split <;> omega

theorem weight_le_actual {s : Sector} (L : List Sector) (z r : ℂ) (inL : s∈L) :
    s.weight ≤ actualBudget s L z r := by
  induction L with
  | nil => simp at inL
  | cons a L ih =>
    change s.weight ≤ (if s.magnitude z r=a.magnitude z r then a.weight else 0) + actualBudget s L z r
    rcases List.mem_cons.mp inL with eq|hit
    · subst a
      simp
    · exact (ih hit).trans (Nat.le_add_left _ _)

theorem witnesses_of_rows {n m p fixed : ℕ} (hn : 2≤n) (hm : 0<m) (hp : p≤1)
    (df : fixed∣n) (dv : (if fixed=n then m else n)∣n) {r : ℝ} (hr : 0<r) (neq : r≠1)
    {a b : Sector} (ha : a∈sectors n m p fixed) (hb : b∈sectors n m p fixed)
    (different : a.magnitude (zeta n) (r:ℂ) ≠ b.magnitude (zeta n) (r:ℂ))
    (first : actualBudget a (sectors n m p fixed) (zeta n) (r:ℂ) ≤ n+m)
    (second : actualBudget b (sectors n m p fixed) (zeta n) (r:ℂ) ≤ n+m) :
    Witnesses 2 (n+m) (blockTotal n m p fixed r) := by
  classical
  obtain ⟨u,hu,ua,wa⟩ := sector_live hn hm hp df dv hr neq ha
  obtain ⟨v,hv,vb,wb⟩ := sector_live hn hm hp df dv hr neq hb
  have ne : u≠v := by
    intro eq
    apply different
    rw [ua,vb,eq]
  have lowU := wa.trans (weight_le_actual _ (zeta n) (r:ℂ) ha)
  have lowV := wb.trans (weight_le_actual _ (zeta n) (r:ℂ) hb)
  rw [budget_eq n m p fixed hn hp df dv r u a ua] at lowU first
  rw [budget_eq n m p fixed hn hp df dv r v b vb] at lowV second
  refine ⟨{u,v},by simp [ne],?_⟩
  intro w hw
  rcases mem_insert.mp hw with eq|last
  · subst w
    exact ⟨hu,lowU,first⟩
  · have eq := mem_singleton.mp last
    subst w
    exact ⟨hv,lowV,second⟩

private theorem lookup_mem {α : Type*} [Inhabited α] (L : List α) (i : ℕ) (hi : i<L.length) :
    (L[i]?).getD default ∈ L := by
  rw [List.getElem?_eq_getElem hi]
  simpa only [Option.getD_some] using (List.getElem_mem (l := L) (i := i) hi)

/-- The two zero-based row identifiers in a verified computational witness
give two distinct positive real values of physical weight at most n+m. -/
theorem checked_witnesses (F : FieldData) (verified : valid F=true) (pos : 0<F.order)
    {n m p : ℕ} (hn : 2≤n) (hm : 0<m) (hp : p≤1) (primitive : IsPrimitiveRoot (zeta n) F.order)
    (w : Witness) (df : w.fixedOrder∣n) (dv : (if w.fixedOrder=n then m else n)∣n)
    (check : verifies F n m p w=true) {r : ℝ} (hr : 0<r) (neq : r≠1)
    (radius : (r:ℂ)^2-(firstCos n p w).value (zeta n)*(r:ℂ)+(firstConstant n w).value (zeta n)=0) :
    Witnesses 2 (n+m) (blockTotal n m p w.fixedOrder r) := by
  have r0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have r1 : (r:ℂ) ≠ 1 := by exact_mod_cast neq
  have rm : (r:ℂ) ≠ -1 := by exact_mod_cast (show r≠-1 by linarith)
  obtain ⟨i,j,different,first,second⟩ := certified_rows F verified pos primitive n m p w check radius r0 r1 rm
  exact witnesses_of_rows hn hm hp df dv hr neq (lookup_mem _ _ i) (lookup_mem _ _ j) different first second

/-- At the chosen parity and normalization, a certified serialized witness
gives actual rare distances in the measured Euclidean configuration. -/
theorem checked_physical (F : FieldData) (verified : valid F=true) (pos : 0<F.order)
    {n m p : ℕ} (hn : 2≤n) (hm : 0<m) (hp : p≤1) (primitive : IsPrimitiveRoot (zeta n) F.order)
    (w : Witness) (df : w.fixedOrder∣n) (dv : (if w.fixedOrder=n then m else n)∣n)
    (check : verifies F n m p w=true) {r : ℝ} (hr : 0<r) (neq : r≠1)
    (radius : (r:ℂ)^2-(firstCos n p w).value (zeta n)*(r:ℂ)+(firstConstant n w).value (zeta n)=0)
    (S : Finset Erdos132.CircleIncidence.Plane) (size : S.card=n+m) {c : ℝ} (hc : 0<c)
    (counts : ∀ u : ℝ, 0<u → OMA.S_erdos_132.pairMultiplicity S (c*Real.sqrt u)=
      blockTotal n m p w.fixedOrder r u) :
    2 ≤ (OMA.S_erdos_132.rareDistances S).card :=
  Erdos132.WeightedChordWitness.project S 2 (n+m) size c hc _ counts
    (checked_witnesses F verified pos hn hm hp primitive w df dv check hr neq radius)

end Erdos132.CertifiedSectorWitness
#print axioms Erdos132.CertifiedSectorWitness.positive_internal
#print axioms Erdos132.CertifiedSectorWitness.positive_cross
#print axioms Erdos132.CertifiedSectorWitness.sector_live
#print axioms Erdos132.CertifiedSectorWitness.weight_le_actual
#print axioms Erdos132.CertifiedSectorWitness.witnesses_of_rows
#print axioms Erdos132.CertifiedSectorWitness.checked_witnesses
#print axioms Erdos132.CertifiedSectorWitness.checked_physical
