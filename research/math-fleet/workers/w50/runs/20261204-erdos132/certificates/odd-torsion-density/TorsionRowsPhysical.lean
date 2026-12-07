import UnitShellRarity
import TorsionEnergy
import DiamondEight
import DihedralSpokes

namespace Erdos132.TorsionRowsPhysical

open OddGridAxis OddGridSpectrum OddOrbitPure PhysicalOddSpokes
open scoped Classical BigOperators

theorem dot {α β : Type*} [DecidableEq α] [DecidableEq β] (B : Finset α) (T : Finset β)
    (f h : α→β) (support : ∀x∈B,f x∈T) :
    (∑t∈T,(B.filter (fun x => f x=t)).card*(B.filter (fun x => h x=t)).card)=
    ((B×ˢB).filter (fun e => f e.1=h e.2)).card := by
  classical
  let S := (B×ˢB).filter (fun e => f e.1=h e.2)
  have maps : Set.MapsTo (fun e : α×α => f e.1) (↑S : Set (α×α)) (↑T : Set β) := by
    intro e he
    exact support _ (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  change _=S.card
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro t _
  have cells : S.filter (fun e => f e.1=t)=(B.filter (fun x => f x=t))×ˢ(B.filter (fun x => h x=t)) := by
    ext e
    simp only [S,Finset.mem_filter,Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨x,y⟩,same⟩,ft⟩
      exact ⟨⟨x,ft⟩,⟨y,same.symm.trans ft⟩⟩
    · rintro ⟨⟨x,ft⟩,⟨y,ht⟩⟩
      exact ⟨⟨⟨x,y⟩,ft.trans ht.symm⟩,ft⟩
  rw [cells,Finset.card_product]

def related (q : ℕ) (p v : ℂ) : Prop :=
  ∃z : ℂ,z^q=1 ∧ (v=z*p ∨ v=z*(starRingEnd ℂ) p)

theorem incidence {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Nat.Coprime 2 q)
    (three : 2<q) (A B G : Finset ℂ) (gridB : B⊆grid q) (bA : B⊆A) (gA : G⊆A)
    (nz : ∀p∈G,p≠0) (unique : ∀p∈G,∀v∈G,p≠v → ¬related q p v)
    (occupied : 0<G.card) :
    B.card^2*G.card≤((palette A).card+1)*(2*B.card+8*(G.card-1)) := by
  classical
  let T := insert 0 (palette A)
  let w (p d : ℂ) := (B.filter (fun x => sqd p x=d)).card
  have pos : 0<q := by omega
  have root {x : ℂ} (xB : x∈B) := (mem_grid pos).mp (gridB xB)
  have unit {x : ℂ} (xB : x∈B) := unit_of_root pos.ne' (root xB)
  have supported {p : ℂ} (pG : p∈G) : ∀x∈B,sqd p x∈T := by
    intro x xB
    by_cases eq : p=x
    · exact Finset.mem_insert.mpr (Or.inl (by simp [eq,sqd]))
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(p,x),Finset.mem_offDiag.mpr ⟨gA pG,bA xB,eq⟩,rfl⟩)
  have sumrow {p : ℂ} (pG : p∈G) : (∑d∈T,w p d)=B.card :=
    (Finset.card_eq_sum_card_fiberwise (show Set.MapsTo (sqd p) (↑B : Set ℂ) (↑T : Set ℂ)
      from supported pG)).symm
  have each {p v : ℂ} (pG : p∈G) (vG : v∈G) (diff : p≠v) :
      (∑d∈T,w p d*w v d)≤8 := by
    rw [show (∑d∈T,w p d*w v d)=((B×ˢB).filter (fun e => sqd p e.1=sqd v e.2)).card from
      dot B T (sqd p) (sqd v) (supported pG)]
    let S := (B×ˢB).filter (fun e => dist p e.1=dist v e.2)
    have identical : (B×ˢB).filter (fun e => sqd p e.1=sqd v e.2)=S := by
      ext e
      simp only [S,Finset.mem_filter]
      exact and_congr_right (fun _ => UnitShellRarity.true_square (d:=dist v e.2) dist_nonneg)
    rw [identical]
    by_cases eq : ‖p‖=‖v‖
    · have empty : S=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨be,spoke⟩ := Finset.mem_filter.mp he
        obtain ⟨xb,yb⟩ := Finset.mem_product.mp be
        exact unique p pG v vG diff (DihedralSpokes.same_radius (unit xb) (unit yb)
          (root xb) (root yb) eq.symm spoke.symm)
      simp [empty]
    · exact DiamondElimination.physical_eight hz odd three (B×ˢB) p v (nz p pG) (nz v vG) eq
        (fun e he => ⟨root (Finset.mem_product.mp he).1,root (Finset.mem_product.mp he).2⟩)
  have total := TorsionEnergy.representatives G T w B.card 8 occupied (fun _ h => sumrow h) (by
    intro p hp
    have lim (d : ℂ) (_hd : d∈T) : w p d*w p d≤2*w p d := by
      exact Nat.mul_le_mul_right _ (UnitShellRarity.two_neighbors B (fun _ h => unit h) (nz p hp) d)
    have weighted := Finset.sum_le_sum (s:=T) lim
    rw [←Finset.mul_sum,sumrow hp] at weighted
    exact weighted) (fun _ h _ k neq => each h k neq)
  exact total.trans (Nat.mul_le_mul_right _ (Finset.card_insert_le 0 (palette A)))

#print axioms dot
#print axioms incidence

end Erdos132.TorsionRowsPhysical
