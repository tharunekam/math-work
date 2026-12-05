import TriangularModels
import EisensteinPlanarSites

namespace Erdos132.LatticeRareExamples

open Finset Erdos132.PlanarGram Erdos132.EisensteinTernary
open Erdos132.EisensteinPlanarFamily (embed embed_injective embed_norm)
open OMA.S_erdos_132 (pairMultiplicity rareDistances minRareCount)

def square (p q : Site) : ℕ := (normSq p q).toNat

def labels (S : Finset Site) : Finset ℕ := S.offDiag.image (fun p => square p.1 p.2)

def frequency (S : Finset Site) (k : ℕ) : ℕ :=
  (S.offDiag.filter (fun p => square p.1 p.2 = k)).card / 2

def rareLabels (S : Finset Site) : Finset ℕ :=
  (labels S).filter (fun k => 1 ≤ frequency S k ∧ frequency S k ≤ S.card)

noncomputable def lengthOf (k : ℕ) : ℝ := Real.sqrt (k:ℝ)

private theorem length_inj : Function.Injective lengthOf := by
  intro a b h
  have eq := congrArg (fun x : ℝ => x^2) h
  change (Real.sqrt (a:ℝ))^2 = (Real.sqrt (b:ℝ))^2 at eq
  rw [Real.sq_sqrt (Nat.cast_nonneg a), Real.sq_sqrt (Nat.cast_nonneg b)] at eq
  exact_mod_cast eq

private theorem site_metric (p q : Site) : dist (embed p) (embed q) = lengthOf (square p q) := by
  have real_nonneg : 0 ≤ (normSq p q : ℝ) := by rw [embed_norm]; positivity
  have nonneg : 0 ≤ normSq p q := by exact_mod_cast real_nonneg
  have int_eq : ((square p q : ℕ) : ℤ) = normSq p q := Int.toNat_of_nonneg nonneg
  have real_eq : (square p q : ℝ) = (normSq p q : ℝ) := by exact_mod_cast int_eq
  rw [lengthOf, real_eq, embed_norm, Real.sqrt_sq dist_nonneg]

noncomputable def physical (S : Finset Site) : Finset Plane := S.map ⟨embed,embed_injective⟩

private noncomputable def pairs : (Site × Site) ↪ (Plane × Plane) where
  toFun p := (embed p.1, embed p.2)
  inj' := by
    intro x y h
    exact Prod.ext (embed_injective (congrArg Prod.fst h)) (embed_injective (congrArg Prod.snd h))

private theorem off_map (S : Finset Site) : (physical S).offDiag = S.offDiag.map pairs := by
  classical
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,fun eq => ne (congrArg embed eq)⟩,rfl⟩
  · intro h
    obtain ⟨⟨p,q⟩,hp,h⟩ := mem_map.mp h
    obtain ⟨pa,qa,ne⟩ := mem_offDiag.mp hp
    change (embed p,embed q)=(x,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact mem_offDiag.mpr ⟨mem_map.mpr ⟨p,pa,rfl⟩,mem_map.mpr ⟨q,qa,rfl⟩,embed_injective.ne ne⟩

theorem physical_frequency (S : Finset Site) (k : ℕ) :
    pairMultiplicity (physical S) (lengthOf k) = frequency S k := by
  classical
  unfold pairMultiplicity frequency
  rw [off_map,filter_map,card_map]
  have filters : S.offDiag.filter ((fun p : Plane × Plane => dist p.1 p.2 = lengthOf k) ∘ pairs) =
      S.offDiag.filter (fun p => square p.1 p.2 = k) := by
    apply filter_congr
    intro p _
    change (dist (embed p.1) (embed p.2) = lengthOf k) ↔ square p.1 p.2 = k
    rw [site_metric, length_inj.eq_iff]
  rw [filters]

theorem physical_lengths (S : Finset Site) :
    (physical S).offDiag.image (fun p => dist p.1 p.2) = (labels S).image lengthOf := by
  classical
  rw [off_map,map_eq_image,image_image,labels,image_image]
  apply image_congr
  intro p _
  exact site_metric p.1 p.2

/-- All rare Euclidean lengths in an arbitrary finite triangular-lattice
set are obtained by taking square roots of the rare integral norm labels. -/
theorem physical_rare (S : Finset Site) : rareDistances (physical S) = (rareLabels S).image lengthOf := by
  classical
  have card : (physical S).card = S.card := by simp [physical]
  ext d
  constructor
  · intro hd
    obtain ⟨value,bounds⟩ := mem_filter.mp hd
    rw [physical_lengths] at value
    obtain ⟨k,hk,rfl⟩ := mem_image.mp value
    rw [physical_frequency,card] at bounds
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,bounds⟩,rfl⟩
  · intro hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    obtain ⟨label,bounds⟩ := mem_filter.mp hk
    apply mem_filter.mpr
    constructor
    · rw [physical_lengths]
      exact mem_image.mpr ⟨k,label,rfl⟩
    · rwa [physical_frequency,card]

theorem rare_card (S : Finset Site) : (rareDistances (physical S)).card = (rareLabels S).card := by
  classical
  rw [physical_rare,card_image_of_injective _ length_inj]

private def reflect (p : Site) : Site := (p.1,-p.2)
def twelve : Finset Site := (TriangularModels.triangular.map reflect).toFinset
def eleven : Finset Site := twelve.erase (1,-1)
def thirteen : Finset Site := (TriangularModels.hexagram.map reflect).toFinset

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem model_labels :
    (eleven.card = 11 ∧ rareLabels eleven = {4,9}) ∧
    (twelve.card = 12 ∧ rareLabels twelve = {4,7,9}) ∧
    (thirteen.card = 13 ∧ rareLabels thirteen = {7,9,12}) := by decide

theorem exact_counts :
    ((physical eleven).card=11 ∧ (rareDistances (physical eleven)).card=2) ∧
    ((physical twelve).card=12 ∧ (rareDistances (physical twelve)).card=3) ∧
    ((physical thirteen).card=13 ∧ (rareDistances (physical thirteen)).card=3) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := model_labels
  refine ⟨⟨by simpa only [physical,card_map] using a, ?_⟩,
    ⟨by simpa only [physical,card_map] using c, ?_⟩,
    ⟨by simpa only [physical,card_map] using e, ?_⟩⟩
  · rw [rare_card,b]
    decide
  · rw [rare_card,d]
    decide
  · rw [rare_card,f]
    decide

private theorem min_le (A : Finset Plane) : minRareCount A.card ≤ (rareDistances A).card := by
  unfold minRareCount
  apply csInf_le (s := {k : ℕ | ∃ B : Finset Plane, B.card = A.card ∧ (rareDistances B).card = k})
  · exact ⟨0,fun _ _ => Nat.zero_le _⟩
  · exact ⟨A,rfl,rfl⟩

theorem upper_bounds : minRareCount 11 ≤ 2 ∧ minRareCount 12 ≤ 3 ∧ minRareCount 13 ≤ 3 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := exact_counts
  exact ⟨by simpa [a,b] using min_le (physical eleven),
    by simpa [c,d] using min_le (physical twelve),
    by simpa [e,f] using min_le (physical thirteen)⟩

end Erdos132.LatticeRareExamples

#print axioms Erdos132.LatticeRareExamples.physical_rare
#print axioms Erdos132.LatticeRareExamples.exact_counts
#print axioms Erdos132.LatticeRareExamples.upper_bounds
#print axioms Erdos132.LatticeRareExamples.physical_lengths
