import FieldRegisteredGeometry
import FieldTablesSplit

namespace Erdos132.FieldTables
open Finset
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FieldQuota (Root)
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (pairMultiplicity)

/-- For a registered realized field core, the full pair partition, the physical
labels, every quota, and the two-omission exception are derived from the set.
The only frequency hypotheses are the canonical multiplicities on A itself. -/
theorem exclude_actual_registered (A sites : Finset Plane) (m : Model) (q : Root)
    (registered : Registered m q) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    (x : Nat → Plane) {s t D : ℝ} (positive : 0<s) (root : equation m.m t=0)
    (realizes : Realizes m s t x) (distinct : ∀ i<m.n, ∀ j<m.n, i≠j → x i≠x j)
    (site : ∀ p∈sites, Exterior m s t D x p) (nonempty : sites.Nonempty)
    (sizeA : A.card=11) (sizeCore : m.n=6 ∨ m.n=7 ∨ m.n=8 ∨ m.n=9)
    (sizeOut : sites.card=11-m.n) (coverA : ∀ p∈A, p∈sites ∨ ∃ i<m.n, x i=p)
    (key : Plane → Nat) (injKey : Set.InjOn key (sites : Set Plane))
    (allowed : ∀ u∈A, ∀ v∈A, u≠v →
      length s u v∈m.palette.map (fun z => eval z t) ∨ length s u v=D)
    (radii : Nat → ℝ) (nonneg : ∀ k≤4, 0≤radii k)
    (squared : ∀ k≤4, (radii k)^2=s*((m.palette.map (fun z => eval z t))++[D]).getD k 0)
    (rare : pairMultiplicity A (radii 4)≤7) (popular : ∀ k<4, 12≤pairMultiplicity A (radii k))
    (diameter : ∀ p∈sites, ∀ v∈sites, sqDist p v≤s*D) : False := by
  classical
  have record := registered
  obtain ⟨fieldOK,_,linked,irr,_,special,short,bind⟩ := record
  have coeff := FieldSpoke.AnchorCover.coefficients short
  let chart : Chart m s t x := ⟨positive.ne',root,irr,realizes,coeff.1,fun g hg => (coeff.2 g hg).1,fieldOK⟩
  obtain ⟨p,hp⟩ := nonempty
  have fresh := (site p hp).fresh
  have nd := evaluated_palette chart indexed fresh
  have four : m.palette.length=4 := by
    have h := fieldOK
    unfold FieldSpoke.Model.check at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  have npos : 0<m.n := by rcases sizeCore with h|h|h|h <;> omega
  let word := physicalWord m s t x
  let L := splitEdges m x sites key
  let labels := edgeLabel m s t
  let outer := FieldQuota.oriented sites key
  let ws := sites.toList.map word
  have total := partition_complete A sites m x key injKey sizeA sizeOut sizeCore coverA indexed
  have metric (k) (hk : k≤4) (e : Plane × Plane) (he : e∈L) :
      labels e=k ↔ dist e.1 e.2=radii k := by
    have both : e∈A.offDiag := by
      apply Finset.mem_toList.mp
      exact total.mem_iff.mp (List.mem_append_left _ he)
    obtain ⟨u,v,ne⟩ := mem_offDiag.mp both
    exact label_iff_distance positive (nonneg k hk) nd (allowed _ u _ v ne) (by omega) (squared k hk)
  have inject := word_injective_from_certificate sites positive chart four site npos short bind
  have wsND : ws.Nodup := List.Nodup.map_on
    (fun u hu v hv => inject (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv)) (by simp)
  have order (w) : w∈ws ↔ w∈sites.image word := by simp [ws]
  have parts : (FieldQuota.prefixColours q ws++outer.map labels).Perm (L.map labels) := by
    change List.Perm _ (((coreEdges m x++crossEdges m x sites.toList)++outer).map (edgeLabel m s t))
    rw [List.map_append,prefix_colours chart indexed fresh linked sites.toList] <;> exact List.Perm.refl _
  have outerLen := (FieldQuota.orientations_complete sites key injKey).length_eq
  have twice : outer.length+outer.length=sites.card*(sites.card-1) := by
    simpa only [outer,List.length_append,List.length_map,Finset.length_toList,Finset.offDiag_card,
      Nat.mul_sub,Nat.mul_one] using outerLen
  have budget : (outer.map labels).length≤sites.card*(sites.card-1)/2 := by
    rw [List.length_map]
    omega
  have sizes : m.n=q.size ∧ m.word=q.word := of_decide_eq_true (Bool.and_eq_true_iff.mp linked).1
  exact exclude_registered_pairs A sites m q registered x positive root realizes distinct site nonempty
    (by simpa only [←sizes.1] using sizeOut) L total labels radii metric ws (outer.map labels) wsND order
    parts budget rare popular diameter

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.exclude_actual_registered
