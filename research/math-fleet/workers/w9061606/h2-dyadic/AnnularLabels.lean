module
public import GapCells
public import CodeEnergy
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Erdos1191.AnnularLabels
open Finset EndpointTriangle EndpointScale

private theorem grow (b : ℕ → ℕ) {a c : ℕ} (le : a≤c) :
    markPrefix b (4^a) ⊆ markPrefix b (4^c) := by
  intro x hx
  obtain ⟨⟨pos,bound⟩,xm⟩ := in_prefix.mp hx
  exact in_prefix.mpr ⟨⟨pos,bound.trans (Nat.pow_le_pow_right (by decide) le)⟩,xm⟩

/-- The cumulative counting energy in a finite interval of scales forces
actual labels in the indicated interval of lower endpoints. -/
theorem window (b : ℕ → ℕ) (h : Consistent b) (r k G : ℕ) (pos : 0<G) (size : G≤4^r) :
    let profile (i : ℕ) := ((count b (r+i):ℚ)-count b r)/(2:ℚ)^(r+i)
    let D := (Icc 1 G).filter (fun d => 4^r < b d ∧ b d ≤ 4^(r+k))
    (G:ℚ) * (∑ i∈range (k+1), (profile i)^2) ≤
      8*((count b (r+k):ℚ)-count b r) + 16*D.card := by
  classical
  intro profile D
  let E (i : ℕ) := markPrefix b (4^(r+i+1)) \ markPrefix b (4^(r+i))
  let U (i : ℕ) := (4:ℕ)^(r+i+1)
  let region := Ioc ((4:ℕ)^r) (4^(r+k))
  have count_mono {a c : ℕ} (le : a≤c) : count b a≤count b c := card_le_card (grow b le)
  have card_eq (i) : (E i).card=count b (r+i+1)-count b (r+i) :=
    card_sdiff_of_subset (grow b (by omega))
  have card_q (i) : ((E i).card:ℚ)=(count b (r+i+1):ℚ)-count b (r+i) := by
    rw [card_eq,Nat.cast_sub (count_mono (by omega))]
  have points (i) (x) (hx : x∈E i) : Mark b x ∧ 4^(r+i)<x ∧ x≤4^(r+i+1) := by
    obtain ⟨hi,lo⟩ := mem_sdiff.mp hx
    obtain ⟨⟨xp,small⟩,xm⟩ := in_prefix.mp hi
    exact ⟨xm,by by_contra! le; exact lo (in_prefix.mpr ⟨⟨xp,le⟩,xm⟩),small⟩
  have marked (i) (hi : i∈range k) (x) (hx : x∈E i) : Mark b x ∧ x≤U i ∧ x∈region := by
    obtain ⟨xm,xl,xu⟩ := points i x hx
    exact ⟨xm,xu,mem_Ioc.mpr ⟨(Nat.pow_le_pow_right (by decide) (show r≤r+i by omega)).trans_lt xl,
      xu.trans (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hi; omega))⟩⟩
  have apart (i) (_hi : i∈range k) (j) (_hj : j∈range k) (x) (hx : x∈E i) (hy : x∈E j) : i=j := by
    have ex (i j : ℕ) (hi : x∈E i) (hj : x∈E j) (lt : i<j) : False := by
      have sep := Nat.pow_le_pow_right (n:=4) (by decide) (show r+i+1≤r+j by omega)
      exact (Nat.not_lt_of_ge ((points _ x hi).2.2.trans sep)) (points _ x hj).2.1
    rcases lt_trichotomy i j with ij|ij|ji
    · exact (ex i j hx hy ij).elim
    · exact ij
    · exact (ex j i hy hx ji).elim
  have base (i) (_hi : i∈range k) : G≤U i :=
    size.trans (Nat.pow_le_pow_right (by decide) (show r≤r+i+1 by omega))
  have gaps := GapCells.family_energy b h G pos (range k) E U region base marked apart
  have labels : ((Icc 1 G).filter (fun d => b d∈region))=D := by
    ext d
    simp [region,D]
  rw [labels] at gaps
  have total (t : ℕ) : (∑ i∈range t, ((E i).card:ℚ))=(count b (r+t):ℚ)-count b r := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,ih,card_q,show r+(t+1)=r+t+1 by omega]
      ring
  rw [total] at gaps
  let inc : ℕ → ℚ
    | 0 => 0
    | i+1 => ((E i).card:ℚ)/(2:ℚ)^(r+i+1)
  have recu (i) : 2*profile (i+1)=profile i+2*inc (i+1) := by
    dsimp [profile,inc]
    rw [card_q,show r+(i+1)=r+i+1 by omega,pow_succ]
    field_simp
    ring
  have history := CodeEnergy.history_energy profile inc (by simp [profile]) recu k
  have sum_eq : (∑ i∈range (k+1),(inc i)^2) = ∑ i∈range k, ((E i).card:ℚ)^2/(U i:ℕ) := by
    rw [sum_range_succ']
    have point (i : ℕ) : (inc (i+1))^2=((E i).card:ℚ)^2/(U i:ℕ) := by
      dsimp [inc,U]
      rw [div_pow,←pow_mul,Nat.mul_comm (r+i+1),pow_mul]
      push_cast
      rfl
    simp only [point,inc,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
  rw [sum_eq] at history
  have lower := mul_le_mul_of_nonneg_left (show (∑ i∈range (k+1), (profile i)^2)≤
     4*∑ i∈range k, ((E i).card:ℚ)^2/(U i:ℕ) by linarith only [history,sq_nonneg (profile k)])
     (show 0≤(G:ℚ) by positivity)
  linarith only [gaps,lower]

end Erdos1191.AnnularLabels
#print axioms Erdos1191.AnnularLabels.window
