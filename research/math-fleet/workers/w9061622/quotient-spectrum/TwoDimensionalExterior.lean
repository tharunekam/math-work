module

public import Init

@[expose] public section

namespace Erdos552.ExteriorCompression

abbrev H (q : Nat) := q*q+q+1
abbrev lam (q p : Nat) := 4*p-H q
abbrev u (q p : Nat) := 8*p-(q+1)*lam q p
abbrev b (q p s : Nat) := s*lam q p-16*p
abbrev center (q p s : Nat) := (b q p s)^2+32*p*(u q p+b q p s)
abbrev weight (q p : Nat) := 2*(lam q p)^2
abbrev gap (a b : Nat) := (a-b)+(b-a)
abbrev pos (q p s : Nat) :=
  (b q p s)^2*((b q p s)^2+64*p*(u q p+b q p s))
abbrev neg (q p s energy : Nat) :=
  (b q p s)^2*(4*energy*(lam q p)^2+4*(u q p)^2+32*p*(b q p s))
abbrev ell (q s : Nat) := (q+1)*(s-2*q-2)
abbrev cap (q p s : Nat) := (q+4)*s-2*(q+1)*(q+2)-lam q p-2
abbrev residual (q p r₀ r₁ r₂ : Nat) :=
  q*r₀+(q+4)*r₁+(q+2)*r₂-(H q+4*p)

abbrev Const (q p r : Nat) : Prop :=
  H q ≤ r*q+p ∧ (p-q-1)^2 ≤ r*(r*q+p-H q) ∧ (r+1)%2=p%2
abbrev Alt (q p r : Nat) : Prop :=
  3*p ≤ r*(q+4) ∧ (q=12 ∨ (p^2 ≤ r*(r*(q+4)-3*p) ∧ r%2=p%2))
abbrev Zero (q p r : Nat) : Prop := 2*p ≤ r*(q+2) ∧ r%2=0

private structure Ranks where
  constant : Nat
  alternating : Nat
  zero : Nat

private def ranks : Nat → Nat → Ranks
  | 6, 11 => ⟨6, 7, 4⟩
  | 6, 12 => ⟨7, 6, 4⟩
  | 6, 13 => ⟨6, 7, 4⟩
  | 6, 14 => ⟨7, 8, 4⟩
  | 6, 15 => ⟨8, 9, 4⟩
  | 6, 16 => ⟨7, 8, 4⟩
  | 6, 17 => ⟨8, 9, 6⟩
  | 8, 19 => ⟨10, 9, 4⟩
  | 8, 20 => ⟨9, 10, 4⟩
  | 8, 21 => ⟨10, 11, 6⟩
  | 8, 22 => ⟨9, 10, 6⟩
  | 8, 23 => ⟨10, 11, 6⟩
  | 8, 24 => ⟨11, 12, 6⟩
  | 8, 25 => ⟨10, 11, 6⟩
  | 10, 28 => ⟨11, 12, 6⟩
  | 10, 29 => ⟨12, 13, 6⟩
  | 10, 30 => ⟨13, 12, 6⟩
  | 10, 31 => ⟨12, 13, 6⟩
  | 10, 32 => ⟨13, 14, 6⟩
  | 10, 33 => ⟨12, 15, 6⟩
  | 10, 34 => ⟨13, 14, 6⟩
  | 12, 40 => ⟨15, 8, 6⟩
  | 12, 41 => ⟨16, 8, 6⟩
  | 12, 42 => ⟨15, 8, 6⟩
  | 12, 43 => ⟨16, 9, 8⟩
  | 12, 44 => ⟨15, 9, 8⟩
  | 12, 45 => ⟨16, 9, 8⟩
  | 12, 46 => ⟨17, 9, 8⟩
  | _, _ => ⟨0,0,0⟩

private def qAt (i : Fin 4) := 6+2*i.val
private def pBase (q : Nat) := if q=6 then 11 else if q=8 then 19 else if q=10 then 28 else 40
private def pAt (i : Fin 4) (j : Fin 7) := pBase (qAt i)+j.val

set_option maxHeartbeats 0 in
private theorem ranks_checked : ∀ (i : Fin 4) (j : Fin 7),
    let q := qAt i
    let p := pAt i j
    let v := ranks q p
    (v.constant<32 ∧ v.alternating<32 ∧ v.zero<32) ∧
    ∀ x : Fin 32, (Const q p x.val → v.constant≤x.val) ∧
      (Alt q p x.val → v.alternating≤x.val) ∧ (Zero q p x.val → v.zero≤x.val) := by
  decide

private def minGap (q p s : Nat) :=
  max (center q p s-weight q p*cap q p s) (weight q p*ell q s-center q p s)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem compression_checked : ∀ (i : Fin 4) (j : Fin 7) (z : Fin 82),
    let q := qAt i
    let p := pAt i j
    let s := z.val
    let v := ranks q p
    let e := residual q p v.constant v.alternating v.zero
    2*q+2≤s → s≤6*q+9 → 16*p≤s*lam q p → (q+1)*lam q p≤8*p →
    lam q p≤2*(4*p/(q+1)) → 1+v.constant+v.alternating+v.zero≤s →
    ell q s≤cap q p s → pos q p s < (minGap q p s)^2 + neg q p s e := by
  intro i
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> decide

/-- The compression to the span of the exterior incidence vector and 1
excludes all four residual degrees. The squared distance inequality is the
two-by-two trace bound with its denominators cleared. -/
theorem exclude_six_through_twelve (q p s r₀ r₁ r₂ m : Nat)
    (hq : q=6 ∨ q=8 ∨ q=10 ∨ q=12)
    (positive : H q < 4*p) (columns : 16*p≤s*lam q p)
    (nonnegative : (q+1)*lam q p≤8*p) (discrete : lam q p≤2*(4*p/(q+1)))
    (sizes : 2*q+2≤s ∧ s≤6*q+9)
    (rdim : 1+r₀+r₁+r₂≤s) (h₀ : Const q p r₀)
    (h₁ : Alt q p r₁) (h₂ : Zero q p r₂)
    (mBounds : ell q s≤m ∧ m≤cap q p s)
    (compression : (gap (weight q p*m) (center q p s))^2+
      neg q p s (residual q p r₀ r₁ r₂) ≤ pos q p s) : False := by
  let i : Fin 4 := ⟨(q-6)/2,by rcases hq with rfl|rfl|rfl|rfl <;> decide⟩
  have qi : qAt i=q := by rcases hq with rfl|rfl|rfl|rfl <;> rfl
  have pr : pBase q ≤ p ∧ p < pBase q + 7 := by
    rcases hq with rfl | rfl | rfl | rfl
    · change 43<4*p at positive
      change 7*(4*p-43)≤8*p at nonnegative
      change 11≤p ∧ p<18
      omega
    · change 73<4*p at positive
      change 9*(4*p-73)≤8*p at nonnegative
      change 19≤p ∧ p<26
      omega
    · change 111<4*p at positive
      change 11*(4*p-111)≤8*p at nonnegative
      change 28≤p ∧ p<35
      omega
    · change 157<4*p at positive
      change 13*(4*p-157)≤8*p at nonnegative
      change 40≤p ∧ p<47
      omega
  let j : Fin 7 := ⟨p-pBase q,by omega⟩
  have pj : pAt i j=p := by
    change pBase (qAt i)+(p-pBase q)=p
    rw [qi]
    omega
  have data := ranks_checked i j
  dsimp only at data
  rw [qi,pj] at data
  let v := ranks q p
  have hc : v.constant≤r₀ := by
    by_cases h : r₀<32
    · exact ((data.2 ⟨r₀,h⟩).1 h₀)
    · have hh : v.constant<32 := data.1.1; omega
  have ha : v.alternating≤r₁ := by
    by_cases h : r₁<32
    · exact ((data.2 ⟨r₁,h⟩).2.1 h₁)
    · have hh : v.alternating<32 := data.1.2.1; omega
  have hz : v.zero≤r₂ := by
    by_cases h : r₂<32
    · exact ((data.2 ⟨r₂,h⟩).2.2 h₂)
    · have hh : v.zero<32 := data.1.2.2; omega
  have small : s<82 := by rcases hq with rfl|rfl|rfl|rfl <;> omega
  have test := compression_checked i j ⟨s,small⟩
  dsimp only at test
  rw [qi,pj] at test
  have dim : 1+v.constant+v.alternating+v.zero≤s := by omega
  have bad := test sizes.1 sizes.2 columns nonnegative discrete dim (Nat.le_trans mBounds.1 mBounds.2)
  have low := Nat.mul_le_mul_left (weight q p) mBounds.1
  have high := Nat.mul_le_mul_left (weight q p) mBounds.2
  have distance : minGap q p s ≤ gap (weight q p*m) (center q p s) := by
    apply Nat.max_le.mpr
    unfold gap
    constructor <;> omega
  have energies : residual q p v.constant v.alternating v.zero ≤ residual q p r₀ r₁ r₂ :=
    Nat.sub_le_sub_right (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left q hc) (Nat.mul_le_mul_left (q+4) ha)) (Nat.mul_le_mul_left (q+2) hz)) _
  have constants := Nat.mul_le_mul_right ((lam q p)^2) (Nat.mul_le_mul_left 4 energies)
  have negs : neg q p s (residual q p v.constant v.alternating v.zero) ≤
      neg q p s (residual q p r₀ r₁ r₂) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right constants _) _)
  exact Nat.not_le_of_gt bad (Nat.le_trans (Nat.add_le_add (Nat.pow_le_pow_left distance 2) negs) compression)

end Erdos552.ExteriorCompression

#print axioms Erdos552.ExteriorCompression.exclude_six_through_twelve
