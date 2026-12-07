import BisectorGeometry
import UnitShellRarity

namespace Erdos132.BisectorRarity

open OddPlaneTransport OddOrbitPure OddRealRarity MarkedCoreTransfer RotationDivisibility BisectorGeometry
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

noncomputable def interior (A : Finset ℂ) := (A.erase 0).erase 1

theorem inside {A : Finset ℂ} {x : ℂ} : x∈interior A ↔ x∈A ∧ x≠0 ∧ x≠1 := by
  simp only [interior,Finset.mem_erase];tauto

theorem size {A : Finset ℂ} (zero : (0:ℂ)∈A) (one : (1:ℂ)∈A) :
    (interior A).card+2=A.card := by
  have a := Finset.card_erase_add_one zero
  have b := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨one_ne_zero,one⟩ : (1:ℂ)∈A.erase 0)
  dsimp [interior]
  omega

theorem short_count (A : Finset ℂ) (zero : (0:ℂ)∈A) (one : (1:ℂ)∈A)
    (bis : ∀x∈interior A,dist x 0=dist x 1) {d : ℝ} (pos : 0<d) (short : d≤1/2) :
    (A.offDiag.filter (fun p => dist p.1 p.2=d)).card≤2*A.card := by
  classical
  let C := interior A
  let U : Finset ℂ := {0,1}
  let m := (1/2:ℂ)
  let I := (C×ˢC).filter (fun e => dist e.1 e.2=d)
  let L := U.image (fun x => (x,m))
  let H := U.image (fun x => (m,x))
  have line (x : ℂ) (h : x∈C) : x.re=1/2 := real_half (bis x h)
  have alt {x : ℂ} (xa : x∈A) : x∈U ∨ x∈C := by
    by_cases z : x=0
    · left;simp [U,z]
    by_cases o : x=1
    · left;simp [U,o]
    exact Or.inr (inside.mpr ⟨xa,z,o⟩)
  have apex {x y : ℂ} (xu : x∈U) (ya : y∈A) (hit : dist x y=d) : y=m := by
    have yc : y∈C := by
      rcases alt ya with yu|yc
      · simp only [U,Finset.mem_insert,Finset.mem_singleton] at xu yu
        rcases xu with rfl|rfl <;> rcases yu with rfl|rfl <;> norm_num [dist_eq_norm] at hit <;> linarith
      · exact yc
    apply small_radius (line _ yc)
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at xu
    rcases xu with rfl|rfl
    · rw [dist_comm];exact hit.trans_le short
    · rw [bis _ yc,dist_comm];exact hit.trans_le short
  have covers : A.offDiag.filter (fun e => dist e.1 e.2=d)⊆(I∪L)∪H := by
    rintro ⟨x,y⟩ h
    obtain ⟨raw,hit⟩ := Finset.mem_filter.mp h
    obtain ⟨xa,ya,_⟩ := Finset.mem_offDiag.mp raw
    rcases alt xa with xu|xc
    · have ym := apex xu ya hit
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,xu,by rw [ym]⟩))
    · rcases alt ya with yu|yc
      · have xm := apex yu xa ((dist_comm y x).trans hit)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,yu,by rw [xm]⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨xc,yc⟩,hit⟩))
  have i : I.card≤2*C.card := CircleShellBudget.internal C (fun x y => dist x y=d)
    (fun x hx => two_on_line C line hx d)
  have u : U.card≤2 := by simpa only [U,Finset.card_singleton] using Finset.card_insert_le (0:ℂ) ({1}:Finset ℂ)
  have l : L.card≤2 := Finset.card_image_le.trans u
  have h : H.card≤2 := Finset.card_image_le.trans u
  have joined := (Finset.card_le_card covers).trans (Finset.card_union_le _ _)
  have il := Finset.card_union_le I L
  have sum : C.card+2=A.card := size zero one
  omega

theorem transport {A : Finset ℂ} {x y : ℂ} (xa : x∈A) (ya : y∈A) (ne : x≠y)
    (small : (A.offDiag.filter (fun e => dist e.1 e.2=dist x y)).card≤2*A.card) :
    dist x y∈rareDistances (model A) := by
  classical
  let d := dist x y
  have realized : d∈spectrum (model A) := Finset.mem_image.mpr
    ⟨(e x,e y),Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ xa,Finset.mem_image_of_mem _ ya,e.injective.ne ne⟩,
       e.dist_map x y⟩
  have sub : arcs (model A) d⊆OddOrbitCapacity.encodedArcs (model A) square (square d) := by
    intro z hz
    obtain ⟨raw,hit⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨raw,congrArg square hit⟩
  have cap := (Finset.card_le_card sub).trans (arc_bound A (square d))
  have same : arc A (square d)=A.offDiag.filter (fun e => dist e.1 e.2=d) := by
    ext p
    simp only [arc,Finset.mem_filter]
    exact and_congr_right (fun _ => UnitShellRarity.true_square (d:=d) dist_nonneg)
  rw [same] at cap
  refine Finset.mem_filter.mpr ⟨realized,dist_pos.mpr ne,?_⟩
  change (arcs (model A) d).card/2≤(model A).card
  rw [model_count]
  change (A.offDiag.filter (fun e => dist e.1 e.2=d)).card≤2*A.card at small
  omega

theorem two (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (zero : (0:ℂ)∈A) (one : (1:ℂ)∈A) (diam : ∀x∈A,∀y∈A,dist x y≤1) (five : 5≤A.card)
    (unit : ∀u∈R,∀v∈R,u*v=1 → ‖u‖=1) : 2≤(rareDistances (model A)).card := by
  classical
  by_contra! few
  have oneRare := diameter_mem A zero one diam
  have bis (x : ℂ) (hx : x∈interior A) : dist x 0=dist x 1 := by
    obtain ⟨xa,nz,no⟩ := inside.mp hx
    exact bisector A R rot zero one diam (by omega) unit xa nz no
  have count := size zero one
  obtain ⟨x,hx,y,hy,neq,short⟩ := close_pair (interior A) (by omega)
    (fun z hz => real_half (bis z hz)) (fun a ha b hb => diam _ (inside.mp ha).1 _ (inside.mp hb).1)
  have shortRare := transport (inside.mp hx).1 (inside.mp hy).1 neq
    (short_count A zero one bis (dist_pos.mpr neq) short)
  have eq := Finset.card_le_one.mp (by omega : (rareDistances (model A)).card≤1)
    (dist x y) shortRare 1 oneRare
  linarith

#print axioms short_count
#print axioms transport
#print axioms two

end Erdos132.BisectorRarity