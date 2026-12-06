import ConstantDistanceMoment
import OMAStatements.S_erdos_132

namespace Erdos132.SaturatedTenEndpoints

open Finset Erdos132.PlanarGram Erdos132.ConstantDistanceMoment
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical BigOperators

noncomputable def degree (B : Finset Plane) (a : Plane) (d : ℝ) :=
  ((B.erase a).filter (fun x=>dist x a=d)).card

/-- At ten sites, one diameter neighbour and four shorter distance classes
of degree at most two leave no free incidences. -/
theorem all_two (B : Finset Plane) (ten : B.card=10) (a : Plane) (ha : a∈B)
    (D : ℝ) (P : Finset ℝ) (four : P.card=4) (notD : D∉P)
    (palette : ∀ x∈B.erase a, dist x a∈insert D P)
    (mate : degree B a D=1) (cap : ∀ d∈P, degree B a d≤2) :
    ∀ d∈P, degree B a d=2 := by
  classical
  have total := card_eq_sum_card_fiberwise palette
  change (B.erase a).card = ∑ d∈insert D P, degree B a d at total
  rw [card_erase_of_mem ha,ten,sum_insert notD,mate] at total
  intro d hd
  have rest : (∑ e∈P.erase d, degree B a e) ≤ 6 := calc
    _ ≤ ∑ _e∈P.erase d, 2 := sum_le_sum (fun e he => cap e (mem_erase.mp he).2)
    _ = 6 := by simp [card_erase_of_mem hd,four]
  have add := sum_erase_add P (fun e => degree B a e) hd
  have small := cap d hd
  omega

theorem constant_moment (B : Finset Plane) (ten : B.card=10) (D : ℝ) (P : Finset ℝ)
    (four : P.card=4) (notD : D∉P)
    (palette : ∀ a∈B, ∀ x∈B.erase a, dist x a∈insert D P)
    (mate : ∀ a∈B, degree B a D=1) (cap : ∀ a∈B, ∀ d∈P, degree B a d≤2) :
    ∀ a∈B, moment B a = D^2+∑ d∈P, 2*d^2 := by
  classical
  intro a ha
  have regular := all_two B ten a ha D P four notD (palette a ha) (mate a ha) (cap a ha)
  have group := sum_fiberwise_of_maps_to' (palette a ha) (fun d : ℝ => d^2)
  simp only [sum_const,nsmul_eq_mul] at group
  change (∑ d∈insert D P, (degree B a d : ℝ)*d^2) =
    ∑ x∈B.erase a, (dist x a)^2 at group
  rw [sum_insert notD,mate a ha,Nat.cast_one,one_mul] at group
  calc
    _ = ∑ x∈B.erase a, (dist x a)^2 := by
      have add := sum_erase_add B (fun x => (dist x a)^2) ha
      simpa [moment,sqDist,dist_comm a] using add.symm
    _ = D^2+∑ d∈P, (degree B a d : ℝ)*d^2 := group.symm
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro d hd
      rw [regular d hd]
      norm_num

/-- When the exceptional site sees only the four shorter distances it has
the same distance to all ten endpoints. -/
theorem radial (B : Finset Plane) (ten : B.card=10) (D : ℝ) (P : Finset ℝ)
    (four : P.card=4) (notD : D∉P)
    (palette : ∀ a∈B, ∀ x∈B.erase a, dist x a∈insert D P)
    (mate : ∀ a∈B, degree B a D=1) (cap : ∀ a∈B, ∀ d∈P, degree B a d≤2)
    (q : Plane) (old : ∀ x∈B, dist x q∈P) :
    q=center B ∧ ∃ R, ∀ x∈B, dist x q=R := by
  have moments := constant_moment B ten D P four notD palette mate cap
  exact few_radii_of_equal_moments B B (card_pos.mp (by omega)) (fun x hx y hy =>
    (moments x hx).trans (moments y hy).symm) q P old (by omega)

/-- Appending a site which sees no d-edges leaves at most |B| copies of d
as soon as each old vertex has at most two old d-neighbours. -/
theorem short_count (B : Finset Plane) (q : Plane) (d : ℝ)
    (miss : ∀ x∈B, dist x q≠d) (cap : ∀ a∈B, degree B a d≤2) :
    pairMultiplicity (insert q B) d ≤ B.card := by
  classical
  let E := (insert q B).offDiag.filter (fun p=>dist p.1 p.2=d)
  have old {p : Plane×Plane} (hp : p∈E) : p.1∈B ∧ p.2∈B ∧ p.1≠p.2 := by
    obtain ⟨pair,edge⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
    rcases mem_insert.mp hx with eq|hx
    · rcases mem_insert.mp hy with equal|hy
      · exact (ne (eq.trans equal.symm)).elim
      · exact (miss _ hy ((dist_comm _ _).trans (eq ▸ edge))).elim
    · rcases mem_insert.mp hy with eq|hy
      · exact (miss _ hx (eq ▸ edge)).elim
      · exact ⟨hx,hy,ne⟩
  have row (a : Plane) (ha : a∈B) : (E.filter (fun p=>p.1=a)).card ≤ 2 := by
    apply le_trans _ (cap a ha)
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨he,eq⟩ := mem_filter.mp hp
      have facts := old he
      have distance := (mem_filter.mp he).2
      apply mem_filter.mpr
      exact ⟨mem_erase.mpr ⟨eq ▸ facts.2.2.symm,facts.2.1⟩,(dist_comm _ _).trans (eq ▸ distance)⟩
    · intro p hp r hr eq
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) eq
  have total : E.card≤2*B.card := calc
    _ = ∑ a∈B, (E.filter fun e=>e.1=a).card := card_eq_sum_card_fiberwise (fun _ he=>(old he).1)
    _ ≤ ∑ _a∈B, 2 := sum_le_sum row
    _ = _ := by simp [Nat.mul_comm]
  exact Nat.div_le_of_le_mul total

theorem excluded (B : Finset Plane) (ten : B.card=10) (D : ℝ) (P : Finset ℝ)
    (four : P.card=4) (notD : D∉P)
    (palette : ∀ a∈B, ∀ x∈B.erase a, dist x a∈insert D P)
    (mate : ∀ a∈B, degree B a D=1) (cap : ∀ a∈B, ∀ d∈P, degree B a d≤2)
    (q : Plane) (old : ∀ x∈B, dist x q∈P)
    (popular : ∀ d∈P, 12≤pairMultiplicity (insert q B) d) : False := by
  classical
  obtain ⟨_,R,same⟩ := radial B ten D P four notD palette mate cap q old
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<P.card by omega)
  obtain ⟨d,hd,ne⟩ : ∃ d∈P, d≠R := by
    by_cases eq : a=R
    · exact ⟨b,hb,fun meet=>ab (eq.trans meet.symm)⟩
    · exact ⟨a,ha,eq⟩
  have few := short_count B q d (fun x hx eq=>ne (eq.symm.trans (same x hx)))
    (fun x hx=>cap x hx d hd)
  have many := popular d hd
  omega

end Erdos132.SaturatedTenEndpoints

#print axioms Erdos132.SaturatedTenEndpoints.all_two
#print axioms Erdos132.SaturatedTenEndpoints.constant_moment
#print axioms Erdos132.SaturatedTenEndpoints.radial
#print axioms Erdos132.SaturatedTenEndpoints.short_count
#print axioms Erdos132.SaturatedTenEndpoints.excluded
