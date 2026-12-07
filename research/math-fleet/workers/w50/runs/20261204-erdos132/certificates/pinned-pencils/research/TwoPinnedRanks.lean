import FrequentCentralStars

namespace PinnedPencils.TwoPinnedRanks

open Finset OMA.S_erdos_132
open PinnedPencils.CentralStars
open scoped Classical

noncomputable section

abbrev lengths (A : Finset Site) : Finset ℝ :=
  A.offDiag.image fun p => dist p.1 p.2

def above (A : Finset Site) (d : ℝ) : Finset ℝ :=
  (lengths A).filter fun x => d < x

theorem lengths_mono {B A : Finset Site} (h : B ⊆ A) : lengths B ⊆ lengths A := by
  intro d hd
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
  exact mem_image.mpr ⟨p,mem_offDiag.mpr ⟨h hx,h hy,hxy⟩,rfl⟩

theorem above_mono {B A : Finset Site} (h : B ⊆ A) (d : ℝ) :
    above B d ⊆ above A d := by
  intro x hx
  obtain ⟨mem,gt⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨lengths_mono h mem,gt⟩

/-- Two ordered lengths pay two different upper ranks, even after restricting the sites. -/
theorem split_ranks {A B : Finset Site} (sub : B ⊆ A) {e f : ℝ} (lt : e < f)
    (hf : f ∈ lengths A) {R : ℕ} (he : (above A e).card < R+2) :
    (above B e).card ≤ R+1 ∧ (above B f).card ≤ R := by
  classical
  have outer : insert f (above A f) ⊆ above A e := by
    intro x hx
    rcases mem_insert.mp hx with eq|h
    · subst x
      exact mem_filter.mpr ⟨hf,lt⟩
    · obtain ⟨ha,larger⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨ha,lt.trans larger⟩
  have fresh : f ∉ above A f := fun h => (lt_irrefl f) (mem_filter.mp h).2
  have gap := card_le_card outer
  rw [card_insert_of_notMem fresh] at gap
  have small := card_le_card (above_mono sub e)
  have large := card_le_card (above_mono sub f)
  omega

/-- An arbitrary supporting set retains every selected unordered edge when it contains
the initial endpoint of every ordered realization in U. -/
theorem multiplicity_on_support (U B : Finset Site) (d : ℝ)
    (supports : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → dist x y = d → x ∈ B) :
    pairMultiplicity U d ≤ pairMultiplicity B d := by
  classical
  have sub : (U.offDiag.filter fun p => dist p.1 p.2=d) ⊆
      (B.offDiag.filter fun p => dist p.1 p.2=d) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨old,edge⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp old
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨supports x hx y hy ne edge,
      supports y hy x hx ne.symm ((dist_comm y x).trans edge),ne⟩,edge⟩
  have cards := card_le_card sub
  unfold pairMultiplicity
  omega

/-- A common supporting set for the two colors pays the successive upper-rank bounds
4(R+1)+1 and 4R+1. The original edge source U need not itself be contained in B. -/
theorem restricted_rank_sum {A U B : Finset Site} (sub : B⊆A) {e f : ℝ}
    (epos : 0<e) (lt : e<f) (hf : f∈lengths A) {R : ℕ} (he : (above A e).card<R+2)
    (supports : ∀ x ∈ U, ∀ y ∈ U, x≠y → (dist x y=e ∨ dist x y=f) → x∈B) :
    pairMultiplicity U e + pairMultiplicity U f ≤ (8*R+6)*B.card := by
  obtain ⟨erank,frank⟩ := split_ranks sub lt hf he
  have capE := OMA.R_erdos_132_R2.pairMultiplicity_le_of_upper_rank B epos erank
  have capF := OMA.R_erdos_132_R2.pairMultiplicity_le_of_upper_rank B (epos.trans lt) frank
  have ecount := multiplicity_on_support U B e
    (fun x hx y hy hxy edge => supports x hx y hy hxy (Or.inl edge))
  have fcount := multiplicity_on_support U B f
    (fun x hx y hy hxy edge => supports x hx y hy hxy (Or.inr edge))
  calc
    _ ≤ (4*(R+1)+1)*B.card+(4*R+1)*B.card := Nat.add_le_add (ecount.trans capE) (fcount.trans capF)
    _ = (8*R+6)*B.card := by ring

/-- The two-radius upper-rank bound on a supporting set in a real planar configuration. -/
theorem geometry {A B : Finset Site} {a b : Site} (ha : a ∈ A) (hb : b ∈ A)
    (ne : a ≠ b) (diam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ dist a b)
    (sub : B ⊆ A) {e f : ℝ} (epos : 0 < e) (lt : e < f) (hf : f ∈ lengths A)
    (efreq : A.card < pairMultiplicity A e) (ffreq : A.card < pairMultiplicity A f)
    {R : ℕ} (he : (above A e).card < R+2)
    (supports : ∀ x ∈ rest A a b, ∀ y ∈ rest A a b, x ≠ y →
      (dist x y = e ∨ dist x y = f) → x ∈ B) :
    A.card ≤ 4 + (8*R+6)*B.card := by
  have retained := frequent_inside_two_pins A ha hb ne diam lt.ne efreq ffreq
  have limited := restricted_rank_sum sub epos lt hf he supports
  omega

end
end PinnedPencils.TwoPinnedRanks

#print axioms PinnedPencils.TwoPinnedRanks.split_ranks
#print axioms PinnedPencils.TwoPinnedRanks.multiplicity_on_support
#print axioms PinnedPencils.TwoPinnedRanks.restricted_rank_sum
#print axioms PinnedPencils.TwoPinnedRanks.geometry
