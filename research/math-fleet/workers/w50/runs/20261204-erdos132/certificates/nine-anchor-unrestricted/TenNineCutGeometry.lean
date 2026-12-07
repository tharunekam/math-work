import TenNineCut
import NinePrimaryEmbedding
import PrimaryNineClosure
import PhysicalPrimaryCatalogue

namespace Erdos132.TenNineCut

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
open Erdos132.PhysicalPrimaryCatalogue (Measured Covers)
open Erdos132.NineCoreUnrestricted (HasPattern)
open Erdos132.ScarceColourCover (spectrum)
open OMA.S_erdos_132 (rareDistances)

private theorem hue_swap {n k : Nat} [NeZero k] (w : Nat) (i j : Fin n) :
    colour (k:=k) w i j = colour (k:=k) w j i := by
  apply Fin.ext
  change Erdos132.ReflectedPattern.digit n w i.val j.val % k =
    Erdos132.ReflectedPattern.digit n w j.val i.val % k
  simp only [Erdos132.ReflectedPattern.digit,min_comm i.val j.val,max_comm i.val j.val]

private theorem squared_swap (a b : Plane) : sqDist a b=sqDist b a := by
  simp only [sqDist,dist_comm a b]

private theorem unordered {n k : Nat} [NeZero k] {B : Finset Plane} (q : Fin n ≃ B)
    {w : Nat} (measured : Measured (k:=k) q w) {i j a b : Fin n} (ij : i≠j) (ab : a≠b) :
    sqDist (q i).val (q j).val=sqDist (q a).val (q b).val ↔
      colour (k:=k) w i j=colour (k:=k) w a b := by
  rcases lt_or_gt_of_ne ij with ij|ji <;> rcases lt_or_gt_of_ne ab with ab|ba
  · exact measured i j a b ij ab
  · rw [squared_swap (q a).val (q b).val,hue_swap (k:=k) w a b]
    exact measured i j b a ij ba
  · rw [squared_swap (q i).val (q j).val,hue_swap (k:=k) w i j]
    exact measured j i a b ji ab
  · calc
      _ ↔ sqDist (q j).val (q i).val=sqDist (q b).val (q a).val := by
        rw [squared_swap (q i).val (q j).val,squared_swap (q a).val (q b).val]
      _ ↔ colour (k:=k) w j i=colour (k:=k) w b a := measured j i b a ji ba
      _ ↔ _ := by rw [hue_swap (k:=k) w i j,hue_swap (k:=k) w a b]

/-- Any of the 208 ten-site parents supplies a signed nine-site configuration,
even if all 13 points, labels, reflections and site orders are arbitrary. -/
theorem cut_forces (c : Cut) (listed : c∈cuts) [NeZero c.outer.1]
    {A B : Finset Plane} (size : A.card=13) (inside : B⊆A) (q : Fin 10 ≃ B)
    (measured : Measured (k:=c.outer.1) q c.outer.2) : 3≤(rareDistances A).card := by
  classical
  obtain ⟨positive,member,sites,hues,edge⟩ := valid listed
  letI : NeZero c.inner.1 := ⟨Nat.ne_of_gt positive⟩
  have si : Function.Injective (site c) := by
    intro i j same
    by_contra diff
    exact sites i j diff same
  let f : Fin 9 ↪ A :=
    ⟨fun i => ⟨(q (site c i)).val,inside (q (site c i)).property⟩,
      fun _ _ h => si (q.injective (Subtype.ext (congrArg Subtype.val h)))⟩
  have shape : HasPattern (k:=c.inner.1) A f c.inner.2 := by
    intro i j a b ij ab
    change sqDist (q (site c i)).val (q (site c j)).val =
      sqDist (q (site c a)).val (q (site c b)).val ↔ _
    apply (unordered q measured (si.ne ij.ne) (si.ne ab.ne)).trans
    constructor
    · intro outerEq
      have equal := congrArg Fin.val outerEq
      change digit 10 c.outer (site c i) (site c j)=digit 10 c.outer (site c a) (site c b) at equal
      rw [edge i j ij,edge a b ab] at equal
      by_contra diff
      exact hues (colour (k:=c.inner.1) c.inner.2 i j)
        (colour (k:=c.inner.1) c.inner.2 a b) diff equal
    · intro innerEq
      apply Fin.ext
      change digit 10 c.outer (site c i) (site c j)=digit 10 c.outer (site c a) (site c b)
      rw [edge i j ij,edge a b ab]
      exact congrArg (nibble c.hues) (congrArg Fin.val innerEq)
  have known : c.inner∈Erdos132.NineCoreUnrestricted.Catalogue.keys := by
    rw [Erdos132.ThirteenCatalogueReduction.signed_keys]
    exact member
  exact Erdos132.NineCoreUnrestricted.Catalogue.rare_of_core known A size f shape

def ResidualClosed : Prop :=
  ∀ (key : Key), key∈residual → ∀ inst : NeZero key.1, ∀ {A B : Finset Plane},
    A.card=13 → (spectrum A).card≤7 → B⊆A → ∀ q : Fin 10 ≃ B,
    @Measured 10 key.1 inst B q key.2 → 3≤(rareDistances A).card

theorem ten_core (cover : Covers 10 6 Erdos132.TenPrimaryWords.keys) (closed : ResidualClosed)
    {A B : Finset Plane} (size : A.card=13) (narrow : (spectrum A).card≤7)
    (inside : B⊆A) (ten : B.card=10) (old : (spectrum B).card≤6) : 3≤(rareDistances A).card := by
  obtain ⟨key,member,inst,q,shape⟩ := Erdos132.PhysicalPrimaryCatalogue.locate cover (by decide) ten old
  rcases split member with h|h
  · obtain ⟨c,cut,eq⟩ := h
    subst key
    letI : NeZero c.outer.1 := inst
    exact cut_forces c cut size inside q shape
  · exact closed key h inst size narrow inside q shape

/-- The public nine- and ten-site shape classifications together with just
twenty residual geometric extension families suffice at thirteen sites. -/
theorem thirteen
    (nine : Covers 9 6 Erdos132.NineShortMatchingIndex.keys)
    (ten : Covers 10 6 Erdos132.TenPrimaryWords.keys) (closed : ResidualClosed)
    {A : Finset Plane} (size : A.card=13) : 3≤(rareDistances A).card := by
  apply Erdos132.NineCoreUnrestricted.of_narrow A size
  intro narrow
  by_contra fail
  have few : (rareDistances A).card≤2 := by omega
  rcases Erdos132.ThirteenCatalogueReduction.missing_certificate size few with core|core
  · obtain ⟨B,sub,n,levels,_⟩ := core
    exact fail (ten_core ten closed size narrow sub n levels)
  · obtain ⟨B,_,n,levels,short,absent⟩ := core
    exact absent (Erdos132.ThirteenCatalogueReduction.primary_matching_presented
      (Erdos132.NineShortMatchingIndex.primary_presented_of_realizable_embeddings nine n levels) short)

end Erdos132.TenNineCut

#print axioms Erdos132.TenNineCut.cut_forces
#print axioms Erdos132.TenNineCut.ten_core
#print axioms Erdos132.TenNineCut.thirteen
