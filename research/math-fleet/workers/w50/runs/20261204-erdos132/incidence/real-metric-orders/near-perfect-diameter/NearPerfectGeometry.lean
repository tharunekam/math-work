import Mathlib

noncomputable section
namespace Erdos132.NearPerfectGeometry
open scoped Classical BigOperators
open Finset

/-- A full spectrum reflected about K/2, whose strict submaximum spectrum is
    reflected about L/2, is exactly an arithmetic progression. -/
theorem reflected_progression (A : Finset ℝ) (L K : ℝ) (top : L ∈ A)
    (positive : ∀ x ∈ A, 0 < x) (maximum : ∀ x ∈ A, x ≤ L)
    (full : ∀ x ∈ A, K-x ∈ A) (short : ∀ x ∈ A, x < L → L-x ∈ A) :
    ∃ d : ℝ, 0 < d ∧ L = (A.card : ℝ)*d ∧
      A = (Finset.range A.card).image (fun j : ℕ => ((j:ℝ)+1)*d) := by
  classical
  let d := A.min' ⟨L,top⟩
  have dm : d ∈ A := Finset.min'_mem A _
  have least (x : ℝ) (hx : x ∈ A) : d ≤ x := Finset.min'_le A x hx
  have dp := positive d dm
  have center : K = d+L := by
    linarith only [least _ (full L top),maximum _ (full d dm)]
  have forward {x : ℝ} (hx : x ∈ A) (below : x < L) : x+d ∈ A := by
    have step := full _ (short x hx below)
    have eq : K-(L-x) = x+d := by linarith
    rwa [eq] at step
  have back {x : ℝ} (hx : x ∈ A) (above : d < x) : x-d ∈ A := by
    have step := short _ (full x hx) (by linarith : K-x<L)
    have eq : L-(K-x) = x-d := by linarith
    rwa [eq] at step
  let value := fun j : ℕ => ((j:ℝ)+1)*d
  have multipleAux (n : ℕ) : ∀ x ∈ A, (A.filter (· < x)).card = n →
      ∃ j : ℕ, x = value j := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx rank
      rcases eq_or_lt_of_le (least x hx) with eq|lt
      · exact ⟨0,by simpa [value] using eq.symm⟩
      · have pred := back hx lt
        have smaller : (A.filter (· < x-d)).card < n := by
          rw [← rank]
          apply Finset.card_lt_card
          apply lt_of_le_of_ne
          · intro z hz
            obtain ⟨inside,before⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨inside,by linarith⟩
          · intro eq
            have member : x-d ∈ A.filter (· < x) := Finset.mem_filter.mpr ⟨pred,by linarith⟩
            rw [← eq] at member
            exact (lt_irrefl _) (Finset.mem_filter.mp member).2
        obtain ⟨j,hj⟩ := ih _ smaller (x-d) pred rfl
        refine ⟨j+1,?_⟩
        dsimp [value] at hj ⊢
        push_cast
        nlinarith only [hj]
  obtain ⟨q,finalValue⟩ := multipleAux _ L top rfl
  have increasing : StrictMono value := by
    intro i j lt
    have cast : (i:ℝ) < (j:ℝ) := by exact_mod_cast lt
    exact mul_lt_mul_of_pos_right (add_lt_add_right cast 1) dp
  have all (j : ℕ) (small : j ≤ q) : value j ∈ A := by
    induction j with
    | zero => simpa [value] using dm
    | succ j ih =>
      have member := ih (by omega)
      have below : value j < L := by rw [finalValue]; exact increasing (by omega)
      have next := forward member below
      have identity : value (j+1) = value j+d := by dsimp [value]; push_cast; ring
      rwa [identity]
  have form : A = (Finset.range (q+1)).image value := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := multipleAux _ x hx rfl
      have bound := maximum x hx
      rw [hj,finalValue] at bound
      have small : j ≤ q := by
        by_contra! late
        exact (not_lt_of_ge bound) (increasing late)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),hj.symm⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact all j (by have b := Finset.mem_range.mp hj; omega)
  have size : A.card = q+1 := by
    rw [form,Finset.card_image_of_injective _ increasing.injective,Finset.card_range]
  refine ⟨d,dp,?_,?_⟩
  · rw [size]
    simpa [value] using finalValue
  · rw [size]
    exact form

/-- Exactly two representatives of every value, obtained from a bound of two per fiber
    and the total count. -/
theorem saturated_fibers {α β : Type*} (sites : Finset α) (hues : Finset β) (f : α → β)
    (allowed : ∀ x ∈ sites, f x ∈ hues) (size : sites.card = 2*hues.card)
    (bound : ∀ b ∈ hues, (sites.filter (fun x => f x = b)).card ≤ 2) :
    ∀ b ∈ hues, (sites.filter (fun x => f x = b)).card = 2 := by
  classical
  have sum : sites.card = ∑ b ∈ hues, (sites.filter (fun x => f x = b)).card :=
    Finset.card_eq_sum_card_fiberwise allowed
  intro b hb
  apply le_antisymm (bound b hb)
  by_contra! small
  have strict : (∑ c ∈ hues, (sites.filter (fun x => f x = c)).card) < ∑ _c ∈ hues, 2 :=
    Finset.sum_lt_sum bound ⟨b,hb,small⟩
  rw [← sum] at strict
  have absurd : sites.card < 2*hues.card := by simpa [Nat.mul_comm] using strict
  omega

/-- In coordinates centered at O with V=(R,0), two distinct circle points whose
    squared distances to V both equal d are the opposite ordinates on a single chord. -/
theorem two_equal_chords {R d x y z w : ℝ} (rp : 0 < R)
    (circleP : x^2+y^2=R^2) (circleQ : z^2+w^2=R^2)
    (toP : (x-R)^2+y^2=d) (toQ : (z-R)^2+w^2=d)
    (distinct : (x,y) ≠ (z,w)) :
    (2*R)^2*((x-z)^2+(y-w)^2) = 4*d*((2*R)^2-d) := by
  have eq : x=z := by
    have h : (x-z)*R=0 := by nlinarith only [circleP,circleQ,toP,toQ]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right rp.ne')
  subst z
  have same : (y-w)*(y+w)=0 := by nlinarith only [circleP,circleQ]
  have anti : y+w=0 := (mul_eq_zero.mp same).resolve_left (fun h => distinct (Prod.ext rfl (sub_eq_zero.mp h)))
  have proj : 2*R*x=2*R^2-d := by nlinarith only [circleP,toP]
  have yw : w = -y := by linarith
  rw [yw]
  calc
    _ = 16*R^2*(R^2-x^2) := by linear_combination 16*R^2*circleP
    _ = 4*d*((2*R)^2-d) := by
      have h := congrArg (fun z : ℝ => z^2) proj
      change (2*R*x)^2 = (2*R^2-d)^2 at h
      nlinarith only [h]

/-- The two-neighbor chord obstruction for a spectrum of m integral multiples. -/
theorem two_neighbors_contradiction {m j : ℕ} (many : 5 ≤ m) {D d s : ℝ}
    (positive : 0 < d) (top : D=(m:ℝ)*d) (member : s=(j:ℝ)*d)
    (chord : D*s=4*d*(D-d)) : False := by
  rw [top,member] at chord
  have factor : (((m:ℝ)*j)-4*((m:ℝ)-1))*d^2 = 0 := by nlinarith only [chord]
  have calc := (mul_eq_zero.mp factor).resolve_right (ne_of_gt (sq_pos_of_pos positive))
  have mpos : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have highM : (4:ℝ)<m := by exact_mod_cast (show 4<m by omega)
  by_cases low : j ≤ 3
  · have bound : (j:ℝ) ≤ 3 := by exact_mod_cast low
    nlinarith only [calc,highM,mul_nonneg mpos.le (sub_nonneg.mpr bound)]
  · have bound : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
    nlinarith only [calc,mul_nonneg mpos.le (sub_nonneg.mpr bound)]

#print axioms reflected_progression
#print axioms saturated_fibers
#print axioms two_equal_chords
#print axioms two_neighbors_contradiction

end Erdos132.NearPerfectGeometry
