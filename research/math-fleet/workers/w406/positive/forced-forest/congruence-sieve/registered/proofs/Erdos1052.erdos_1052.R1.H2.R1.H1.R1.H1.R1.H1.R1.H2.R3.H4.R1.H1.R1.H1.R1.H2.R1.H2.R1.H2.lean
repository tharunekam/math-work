import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- TheBarLab supplied the registered rule, W43 and W36 the search, and W114
-- the initial rational prices. The 17 positive rows below use smaller checked
-- horizons. The four zero cases use the original verified successor rule.

/-! A 128-bit subset-product sieve for the special prime congruence in
TheBarLab's registered finite Erdős 1052 recurrence. Each unit modulo 256
is ±5^a for a modulo 64. Multiplication rotates the two 64-bit masks
and exchanges them when the sign is negative. -/

namespace MathFleet.W406.Congruence256

private abbrev Group := Bool × Fin 64
private abbrev Mask := BitVec 64 × BitVec 64
private def residue (x : Nat) : Fin 256 := ⟨x%256,Nat.mod_lt _ (by decide)⟩

private def code (r : Fin 256) : Group :=
  let packed := (0x808e08a8c577a4b85f68e84a7d88f02ec92fcf63aca8fe296f446990e0cf89aec96fb4989ee9ee4e7598d06e4a2dc37bbc883faa6d4861a0c00f0aaccd6784f8de6aec426da8b0afcb2bc7738ce87f2b6b4c79b0a04e8baac17f94d81febea4665b890ef4829cb6b9cc8bea869407180 >>> (7*(r.val/2)))%128
  (decide (64 ≤ packed),⟨packed%64,Nat.mod_lt _ (by decide)⟩)

private def combine (c t : Group) : Group := (c.1.xor t.1,c.2+t.2)
private def oddResidue (i : Fin 128) : Fin 256 := ⟨2*i.val+1,by omega⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private noncomputable def multiplicationTable : PLift
    (∀ i j : Fin 128, code (oddResidue i * oddResidue j) =
      combine (code (oddResidue i)) (code (oddResidue j))) :=
  ⟨by decide +kernel⟩

private theorem represented (r : Fin 256) (h : r.val%2=1) :
    ∃ i : Fin 128, oddResidue i = r := by
  exact ⟨⟨r.val/2,by omega⟩,Fin.ext (by change 2*(r.val/2)+1 = r.val; omega)⟩

private def has (s : Mask) (t : Group) :=
  (if t.1 then s.2 else s.1).getLsbD t.2.val

private def unite (a b : Mask) : Mask := (a.1 ||| b.1, a.2 ||| b.2)

private def shift (s : Mask) (c : Group) : Mask :=
  if c.1 then (s.2.rotateLeft c.2.val,s.1.rotateLeft c.2.val)
  else (s.1.rotateLeft c.2.val,s.2.rotateLeft c.2.val)

private def extend (r : Fin 256) (s : Mask) : Mask :=
  if r.val%2=1 then unite s (shift s (code r)) else s

private def mask : List Nat → Mask
  | [] => (1,0)
  | f::xs => extend (residue f) (mask xs)

def avoids (xs : List Nat) := !(has (mask xs) (code 171))

private theorem union_has (a b : Mask) (t : Group) :
    has (unite a b) t = (has a t || has b t) := by
  rcases t with ⟨s,i⟩
  cases s <;> exact BitVec.getLsbD_or

private theorem rot (s : BitVec 64) (a i : Fin 64) :
    (s.rotateLeft a.val).getLsbD (a+i).val = s.getLsbD i.val := by
  rw [BitVec.getLsbD_rotateLeft_of_le a.isLt]
  by_cases h : a.val+i.val < 64
  · have eq : (a+i).val = a.val+i.val := Nat.mod_eq_of_lt h
    rw [eq]
    simp [show ¬ a.val+i.val < a.val by omega,h,show a.val+i.val-a.val=i.val by omega]
  · have eq : (a+i).val = a.val+i.val-64 := by change (a.val+i.val)%64=_; omega
    rw [eq]
    simp [show a.val+i.val-64 < a.val by omega,show 64-a.val+(a.val+i.val-64)=i.val by omega]

private theorem shifted (s : Mask) (c t : Group) :
    has (shift s c) (combine c t) = has s t := by
  rcases c with ⟨p,a⟩
  rcases t with ⟨q,i⟩
  cases p <;> cases q <;> exact rot _ a i

private theorem keep_member (r : Fin 256) (s : Mask) (t : Fin 256)
    (h : has s (code t) = true) : has (extend r s) (code t) = true := by
  unfold extend
  split
  · rw [union_has]
    simp [h]
  · exact h

private theorem keep_product {r t : Fin 256} {s : Mask}
    (hr : r.val%2=1) (ht : t.val%2=1) (hm : has s (code t) = true) :
    has (extend r s) (code (r*t)) = true := by
  have eq : code (r*t) = combine (code r) (code t) := by
    obtain ⟨i,hi⟩ := represented r hr
    obtain ⟨j,hj⟩ := represented t ht
    simpa only [hi,hj] using multiplicationTable.down i j
  rw [extend,if_pos hr,union_has,eq,shifted]
  simp [hm]

private theorem residue_mul (a b : Nat) : residue (a*b) = residue a * residue b :=
  Fin.ext (Nat.mul_mod a b 256)


private theorem mask_sublist {ys xs : List Nat} (sub : ys.Sublist xs) :
    ys.prod%2 = 1 → has (mask xs) (code (residue ys.prod)) = true := by
  induction sub with
  | slnil => decide +kernel
  | cons f _ ih =>
    intro odd
    exact keep_member (residue f) _ _ (ih odd)
  | @cons_cons ys xs f sub ih =>
    intro odd
    change (f*ys.prod)%2=1 at odd
    have fo : f%2=1 := by
      by_cases hz : f%2=0
      · rw [Nat.mul_mod f ys.prod 2,hz,Nat.zero_mul] at odd
        contradiction
      · omega
    have po : ys.prod%2=1 := by
      by_cases hz : ys.prod%2=0
      · rw [Nat.mul_mod f ys.prod 2,hz,Nat.mul_zero] at odd
        contradiction
      · omega
    change has (extend (residue f) (mask xs)) (code (residue (f*ys.prod))) = true
    rw [residue_mul]
    apply keep_product
    · change (f%256)%2 = 1
      omega
    · change (ys.prod%256)%2 = 1
      omega
    · exact ih po

theorem sublist_sound {xs ys : List Nat} (ok : avoids xs = true) (sub : ys.Sublist xs) :
    (6*ys.prod-1)%2097152 ≠ 1 := by
  intro hm
  have mod256 : ys.prod%256 = 171 := by omega
  have odd : ys.prod%2 = 1 := by omega
  have h := mask_sublist sub odd
  have hit : residue ys.prod = 171 := Fin.ext mod256
  rw [hit] at h
  simp [avoids,h] at ok

end MathFleet.W406.Congruence256

namespace MathFleet.W406.Congruence256

open Finset

theorem finite_sound {xs : List Nat} (hn : xs.Nodup) {U : Finset Nat}
    (ok : avoids xs = true) (sub : U ⊆ xs.toFinset) :
    (6*(∏ f∈U,f)-1)%2097152 ≠ 1 := by
  let ys := xs.filter (fun f => decide (f ∈ U))
  have hs : ys.Sublist xs := List.filter_sublist
  have eq : ys.toFinset = U := by
    ext f
    simp only [ys,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hf => ⟨List.mem_toFinset.mp (sub hf),hf⟩⟩
  have prod : (∏ f∈U,f) = ys.prod := by
    rw [← eq]
    simp [List.prod_toFinset _ (hn.sublist hs)]
  rw [prod]
  exact sublist_sound ok hs

end MathFleet.W406.Congruence256

/-! A stable insertion sort with structural recursion for proof-by-reduction.
The Boolean comparison controls only the order. Permutation and membership
hold for every Boolean comparison, including a comparison on child keys. -/
namespace MathFleet.W406.ProofSort

def insert (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insert le x ys

def sort (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insert le x (sort le xs)

theorem insert_perm (le : α → α → Bool) (x : α) (xs : List α) :
    (insert le x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl [x]
  | cons y ys ih =>
    cases h : le x y with
    | false =>
      simpa only [insert, h, Bool.false_eq_true, if_false] using
        (List.Perm.cons y ih).trans (List.Perm.swap x y ys)
    | true => simp [insert, h]

theorem sort_perm (le : α → α → Bool) (xs : List α) : (sort le xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
    exact (insert_perm le x (sort le xs)).trans (List.Perm.cons x ih)

@[simp] theorem mem_sort {le : α → α → Bool} {xs : List α} {x : α} :
    x ∈ sort le xs ↔ x ∈ xs := (sort_perm le xs).mem_iff

end MathFleet.W406.ProofSort

/- The local certificate relation from TheBarLab's merged reduction #94062,
with the initial state left as a parameter. -/
open Finset

namespace MathFleet.W114

def HasWitness (level lower remainingThree scale : ℕ) (primes : Finset ℕ) : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W level lower remainingThree scale primes ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

theorem target_iff_hasWitness :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2 ↔
      HasWitness 46 43 2 16777216 {13, 19, 31, 43} := Iff.rfl

end MathFleet.W114

/- A finite derivation of the local rule gives the existential witness in #94062.
   The arithmetic and the list of outgoing edges can be checked independently.
   The bound and edge formulas below are the canonical ones of @TheBarLab. -/
open Finset

namespace MathFleet.W114

abbrev Family := ℕ → ℕ → ℕ → Finset ℕ → Prop

structure State where
  lower : ℕ
  threes : ℕ
  scale : ℕ
  factors : Finset ℕ
  deriving DecidableEq

def candidate (k j : ℕ) (U : Finset ℕ) : ℕ := 2^k * 3^j * (∏ f ∈ U, f) - 1

def Bounds (b c D : ℕ) (X : Finset ℕ) (z H e : ℕ) (cost : ℕ → ℚ) (rate : ℚ) : Prop :=
  let K := 3^(c+1)*(∏ f ∈ X, f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=candidate 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=candidate k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100

def Edges (F : Family) (b c D : ℕ) (X : Finset ℕ) (z : ℕ) : Prop :=
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=candidate k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   F y (c-j.val) (D*2^k.val) (insert y (X \ U))

def Row (F : Family) (b c D : ℕ) (X : Finset ℕ) : Prop :=
  2 * (3^(c+1) * (∏ f ∈ X, f)) ≤ D ∨
  ∃ z H e : ℕ, ∃ cost : ℕ → ℚ, ∃ rate : ℚ,
    Bounds b c D X z H e cost rate ∧ Edges F b c D X z

def Derives : ℕ → Family
  | 0 => fun _ _ _ _ => False
  | l + 1 => Row (Derives l)

theorem derives_hasWitness {l b c D : ℕ} {X : Finset ℕ}
    (h : Derives l b c D X) : HasWitness l b c D X := by
  refine ⟨Derives, h, ?_, ?_⟩
  · intro b c D X hzero
    exact hzero
  · intro l b c D X hrow
    change Row (Derives l) b c D X at hrow
    rcases hrow with terminal | ⟨z, H, e, cost, rate, bounds, edges⟩
    · exact Or.inl terminal
    · obtain ⟨he, hH, hD, hr, hc, hm, hx, hq, hbudget⟩ := bounds
      exact Or.inr ⟨z, H, e, cost, rate, he, hH, hD, hr, hc, hm, hx, hq, hbudget, edges⟩

theorem derive_terminal {l b c D : ℕ} {X : Finset ℕ}
    (h : 2 * (3^(c+1) * (∏ f ∈ X, f)) ≤ D) : Derives (l+1) b c D X :=
  Or.inl h

theorem derive_row {l b c D z H e : ℕ} {X : Finset ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (bounds : Bounds b c D X z H e cost rate)
    (rows : Finset State)
    (edges : Edges (fun b' c' D' X' => (State.mk b' c' D' X') ∈ rows) b c D X z)
    (child : ∀ s ∈ rows, Derives l s.lower s.threes s.scale s.factors) :
    Derives (l+1) b c D X := by
  refine Or.inr ⟨z, H, e, cost, rate, bounds, ?_⟩
  intro k j U hU
  dsimp only
  intro hk hb hz hp hbad
  exact child _ (edges k j U hU hk hb hz hp hbad)

end MathFleet.W114

namespace MathFleet.W406.Direct61

open MathFleet.W114
private theorem fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
    (P : Fin m → Fin n → Finset ℕ → Prop)
    (d : ∀ k j U, Decidable (P k j U))
    (empty : ((((Finset.univ : Finset (Fin m)).product
      (Finset.univ : Finset (Fin n))).product S).filter
        (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
    ∀ k j U, U ∈ S → P k j U := by
  intro k j U member
  letI : Decidable (P k j U) := d k j U
  by_cases good : P k j U
  · exact good
  · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
    have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
        (Finset.univ : Finset (Fin n))).product S).filter
          (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
    exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)

/- The seventeen positive rows needed by the registered 61 witness, with the four original zero rows supplied separately. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow2 (v0 : Derives 40 257 0 35184372088832 {61,103,127,151,191,257}) (v1 : Derives 40 383 0 2251799813685248 {43,61,103,127,151,191,383}) :
    PLift (Derives 41 191 1 17592186044416 {43,61,103,127,151,191}) := ⟨by
  refine derive_row (z := 384) (H := 2952) (e := 13)
    (cost := fun f => ((if f = 61 then 135 else if f = 103 then 80 else 23 : ℚ) / 32768))
    (rate := (86 / 32768 : ℚ)) ?_ ({⟨257,0,35184372088832,{61,103,127,151,191,257}⟩,⟨383,0,2251799813685248,{43,61,103,127,151,191,383}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact v0
    · exact v1⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow4 :
    PLift (Derives 41 257 1 549755813888 {61,103,127,151,257}) := ⟨by
  refine derive_row (z := 258) (H := 4054) (e := 13)
    (cost := fun f => ((if f = 61 then 270 else if f = 103 then 160 else 33 : ℚ) / 65536))
    (rate := (344 / 65536 : ℚ)) ?_ (∅ : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp at member⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow5 :
    PLift (Derives 41 383 1 35184372088832 {43,61,103,127,151,383}) := ⟨by
  refine derive_row (z := 384) (H := 1557) (e := 13)
    (cost := fun f => ((if f = 61 then 68 else if f = 103 then 40 else 22 : ℚ) / 16384))
    (rate := (43 / 16384 : ℚ)) ?_ (∅ : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp at member⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow6 (v3 : Derives 41 191 0 4398046511104 {43,61,103,113,127,191}) :
    PLift (Derives 42 127 1 68719476736 {43,61,103,113,127}) := ⟨by
  refine derive_row (z := 192) (H := 6585) (e := 13)
    (cost := fun f => ((if f = 43 then 24 else if f = 61 then 270 else if f = 103 then 160 else 20 : ℚ) / 65536))
    (rate := (489 / 65536 : ℚ)) ?_ ({⟨191,0,4398046511104,{43,61,103,113,127,191}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl
    exact v3⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow8 (v2 : Derives 41 191 1 17592186044416 {43,61,103,127,151,191}) (v4 : Derives 41 257 1 549755813888 {61,103,127,151,257}) (v5 : Derives 41 383 1 35184372088832 {43,61,103,127,151,383}) :
    PLift (Derives 42 151 2 274877906944 {43,61,103,127,151}) := ⟨by
  refine derive_row (z := 384) (H := 1000) (e := 13)
    (cost := fun f => ((if f = 61 then 34 else if f = 103 then 20 else 17 : ℚ) / 8192))
    (rate := (17 / 8192 : ℚ)) ?_ ({⟨191,1,17592186044416,{43,61,103,127,151,191}⟩,⟨257,1,549755813888,{61,103,127,151,257}⟩,⟨383,1,35184372088832,{43,61,103,127,151,383}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact v2
    · exact v4
    · exact v5⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow9 :
    PLift (Derives 42 191 1 2199023255552 {13,43,61,127,151,191}) := ⟨by
  refine derive_row (z := 192) (H := 1044) (e := 13)
    (cost := fun f => ((if f = 61 then 9 else 4 : ℚ) / 2048))
    (rate := (15 / 2048 : ℚ)) ?_ (∅ : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp at member⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow10 :
    PLift (Derives 42 191 1 137438953472 {43,61,103,151,191}) := ⟨by
  refine derive_row (z := 192) (H := 1109) (e := 13)
    (cost := fun f => ((if f = 61 then 34 else if f = 103 then 20 else 15 : ℚ) / 8192))
    (rate := (62 / 8192 : ℚ)) ?_ (∅ : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp at member⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow11 :
    PLift (Derives 42 191 1 2199023255552 {19,43,61,103,127,191}) := ⟨by
  refine derive_row (z := 192) (H := 5159) (e := 13)
    (cost := fun f => ((if f = 19 then 217 else if f = 61 then 270 else if f = 103 then 160 else 26 : ℚ) / 65536))
    (rate := (489 / 65536 : ℚ)) ?_ (∅ : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp at member⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow12 (v6 : Derives 42 127 1 68719476736 {43,61,103,113,127}) :
    PLift (Derives 43 113 1 536870912 {43,61,103,113}) := ⟨by
  refine derive_row (z := 128) (H := 792) (e := 13)
    (cost := fun f => ((if f = 61 then 34 else 21 : ℚ) / 8192))
    (rate := (87 / 8192 : ℚ)) ?_ ({⟨127,1,68719476736,{43,61,103,113,127}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl
    exact v6⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow14 :
    PLift (Derives 43 127 1 8589934592 {13,43,61,113,127}) := ⟨by
  refine derive_row (z := 128) (H := 865) (e := 13)
    (cost := fun f => ((if f = 61 then 34 else 19 : ℚ) / 8192))
    (rate := (87 / 8192 : ℚ)) ?_ (∅ : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp at member⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow15 (v8 : Derives 42 151 2 274877906944 {43,61,103,127,151}) (v11 : Derives 42 191 1 2199023255552 {19,43,61,103,127,191}) :
    PLift (Derives 43 127 2 34359738368 {19,43,61,103,127}) := ⟨by
  refine derive_row (z := 192) (H := 4905) (e := 13)
    (cost := fun f => ((if f = 43 then 297 else if f = 61 then 540 else if f = 103 then 319 else if f = 127 then 54 else 433 : ℚ) / 131072))
    (rate := (728 / 131072 : ℚ)) ?_ ({⟨151,2,274877906944,{43,61,103,127,151}⟩,⟨191,1,2199023255552,{19,43,61,103,127,191}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact v8
    · exact v11⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow17 (v9 : Derives 42 191 1 2199023255552 {13,43,61,127,151,191}) :
    PLift (Derives 43 151 2 34359738368 {13,43,61,127,151}) := ⟨by
  refine derive_row (z := 192) (H := 708) (e := 13)
    (cost := fun f => ((if f = 61 then 17 else 12 : ℚ) / 4096))
    (rate := (22 / 4096 : ℚ)) ?_ ({⟨191,1,2199023255552,{13,43,61,127,151,191}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl
    exact v9⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow18 (v10 : Derives 42 191 1 137438953472 {43,61,103,151,191}) :
    PLift (Derives 43 151 2 2147483648 {43,61,103,151}) := ⟨by
  refine derive_row (z := 192) (H := 622) (e := 13)
    (cost := fun f => ((if f = 61 then 34 else 27 : ℚ) / 8192))
    (rate := (43 / 8192 : ℚ)) ?_ ({⟨191,1,137438953472,{43,61,103,151,191}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl
    exact v10⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow21 (v12 : Derives 43 113 1 536870912 {43,61,103,113}) (v15 : Derives 43 127 2 34359738368 {19,43,61,103,127}) (v18 : Derives 43 151 2 2147483648 {43,61,103,151}) :
    PLift (Derives 44 103 2 268435456 {19,43,61,103}) := ⟨by
  refine derive_row (z := 152) (H := 5781) (e := 13)
    (cost := fun f => ((if f = 43 then 382 else if f = 61 then 4316 else if f = 103 then 2552 else 3461 : ℚ) / 1048576))
    (rate := (11038 / 1048576 : ℚ)) ?_ ({⟨113,1,536870912,{43,61,103,113}⟩,⟨127,2,34359738368,{19,43,61,103,127}⟩,⟨151,2,2147483648,{43,61,103,151}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact v12
    · exact v15
    · exact v18⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow23 (v14 : Derives 43 127 1 8589934592 {13,43,61,113,127}) :
    PLift (Derives 44 113 1 67108864 {13,43,61,113}) := ⟨by
  refine derive_row (z := 128) (H := 395) (e := 13)
    (cost := fun f => ((21 : ℚ) / 4096))
    (rate := (44 / 4096 : ℚ)) ?_ ({⟨127,1,8589934592,{13,43,61,113,127}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl
    exact v14⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow26 (v17 : Derives 43 151 2 34359738368 {13,43,61,127,151}) :
    PLift (Derives 44 127 2 4294967296 {13,19,43,61,127}) := ⟨by
  refine derive_row (z := 152) (H := 1399) (e := 13)
    (cost := fun f => ((if f = 19 then 55 else if f = 61 then 68 else 24 : ℚ) / 16384))
    (rate := (173 / 16384 : ℚ)) ?_ ({⟨151,2,34359738368,{13,43,61,127,151}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl
    exact v17⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private noncomputable def checkedRow28 (v19 : Derives 44 71 0 268435456 {13,19,43,61,71}) (v21 : Derives 44 103 2 268435456 {19,43,61,103}) (v23 : Derives 44 113 1 67108864 {13,43,61,113}) (v26 : Derives 44 127 2 4294967296 {13,19,43,61,127}) :
    PLift (Derives 45 61 2 33554432 {13,19,43,61}) := ⟨by
  refine derive_row (z := 128) (H := 3267) (e := 13)
    (cost := fun f => ((if f = 19 then 874 else if f = 43 then 41 else if f = 61 then 270 else 94 : ℚ) / 65536))
    (rate := (690 / 65536 : ℚ)) ?_ ({⟨71,0,268435456,{13,19,43,61,71}⟩,⟨103,2,268435456,{19,43,61,103}⟩,⟨113,1,67108864,{13,43,61,113}⟩,⟨127,2,4294967296,{13,19,43,61,127}⟩} : Finset State) ?_ ?_
  · unfold Bounds
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · unfold Edges
    refine fromFinite _ _ (fun k j U => ?_) ?_
    · infer_instance
    · decide +kernel
  · intro child member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact v19
    · exact v21
    · exact v23
    · exact v26⟩

theorem fromZeroRows
    (v0 : Derives 40 257 0 35184372088832 {61,103,127,151,191,257})
    (v1 : Derives 40 383 0 2251799813685248 {43,61,103,127,151,191,383})
    (v3 : Derives 41 191 0 4398046511104 {43,61,103,113,127,191})
    (v19 : Derives 44 71 0 268435456 {13,19,43,61,71})
    : Derives 45 61 2 33554432 {13,19,43,61} := by
  have v2 := (checkedRow2 v0 v1).down
  have v4 := (checkedRow4).down
  have v5 := (checkedRow5).down
  have v6 := (checkedRow6 v3).down
  have v8 := (checkedRow8 v2 v4 v5).down
  have v9 := (checkedRow9).down
  have v10 := (checkedRow10).down
  have v11 := (checkedRow11).down
  have v12 := (checkedRow12 v6).down
  have v14 := (checkedRow14).down
  have v15 := (checkedRow15 v8 v11).down
  have v17 := (checkedRow17 v9).down
  have v18 := (checkedRow18 v10).down
  have v21 := (checkedRow21 v12 v15 v18).down
  have v23 := (checkedRow23 v14).down
  have v26 := (checkedRow26 v17).down
  have v28 := (checkedRow28 v19 v21 v23 v26).down
  exact v28

end MathFleet.W406.Direct61

/- Product bounds for pruning the subset enumeration in the 43-case certificate. -/

open Finset

namespace MathFleet.W114

/-- Enumerate small products while constructing the subsets. -/
def smallSubsets (cap : ℕ) : List ℕ → Finset (Finset ℕ)
  | [] => {∅}
  | p :: ps =>
    let rest := smallSubsets cap ps
    rest ∪ (rest.image (insert p)).filter (fun U => (∏ f ∈ U, f) ≤ cap)

theorem smallSubsets_complete (cap : ℕ) (xs : List ℕ)
    (positive : ∀ p ∈ xs, 0 < p) {U : Finset ℕ}
    (hU : U ∈ xs.toFinset.powerset) (hcap : (∏ f ∈ U, f) ≤ cap) :
    U ∈ smallSubsets cap xs := by
  induction xs generalizing U with
  | nil => simpa [smallSubsets] using hU
  | cons p ps ih =>
    have hps : ∀ q ∈ ps, 0 < q := fun q hq => positive q (by simp [hq])
    rw [List.toFinset_cons, Finset.powerset_insert, Finset.mem_union] at hU
    change U ∈ smallSubsets cap ps ∪ _
    apply Finset.mem_union.mpr
    rcases hU with hU | hU
    · exact Or.inl (ih hps hU hcap)
    · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      apply Or.inr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨V, ih hps hV ?_, rfl⟩, hcap⟩
      refine le_trans ?_ hcap
      by_cases hp : p ∈ V
      · simp [hp]
      · rw [Finset.prod_insert hp]
        have hp1 : 1 ≤ p := positive p (by simp)
        simpa using Nat.mul_le_mul_right (∏ f ∈ V, f) hp1

theorem product_le_candidate_succ (k j : ℕ) (U : Finset ℕ) :
    (∏ f ∈ U, f) ≤ candidate k j U + 1 := by
  have hm : 1 ≤ 2^k * 3^j := Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^k * 3^j)
  have h : (∏ f ∈ U, f) ≤ (2^k * 3^j) * (∏ f ∈ U, f) := by
    simpa using Nat.mul_le_mul_right (∏ f ∈ U, f) hm
  unfold candidate
  omega

theorem subset_of_candidate_le {xs : List ℕ} (positive : ∀ p ∈ xs, 0 < p)
    {U : Finset ℕ} (hU : U ∈ xs.toFinset.powerset) {k j H : ℕ}
    (h : candidate k j U ≤ H) : U ∈ smallSubsets (H+1) xs :=
  smallSubsets_complete _ _ positive hU
    (le_trans (product_le_candidate_succ _ _ _) (Nat.succ_le_succ h))

end MathFleet.W114

/- An induction on fuel converts a canonical witness into a finite derivation. -/

namespace MathFleet.W114

/-- A witness for the canonical rule yields a finite derivation at each of its states. -/
theorem hasWitness_derives {l b c D : ℕ} {X : Finset ℕ}
    (h : HasWitness l b c D X) : Derives l b c D X := by
  obtain ⟨W, root, zero, step⟩ := h
  suffices all : ∀ l b c D X, W l b c D X → Derives l b c D X from all _ _ _ _ _ root
  intro l
  induction l with
  | zero =>
    intro b c D X hw
    exact (zero b c D X hw).elim
  | succ l ih =>
    intro b c D X hw
    rcases step l b c D X hw with ht | ⟨z, H, e, cost, rate, he, hH, hD, hr, hc, hm, hx, hq, hbudget, edges⟩
    · exact Or.inl ht
    · refine Or.inr ⟨z, H, e, cost, rate, ⟨he, hH, hD, hr, hc, hm, hx, hq, hbudget⟩, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hb hz hp hbad
      exact ih _ _ _ _ (edges k j U hU hk hb hz hp hbad)

end MathFleet.W114

/- SPDX-License-Identifier: Apache-2.0
Adapted from Julian Ibarz (@julianibarz), open-math-agents PR 172928, commit
89d6f683a622607ed3135d634b886070138c0233, Git blob ef22b1ea181f9362817a8bc9376345bd7408981a.
The original references below are retained. This adaptation exposes the generic
certificate interface and derives the W114 local recurrence for any c = 0 root.
-/

/- References:
- Parent reduction and exact H2 statement (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H1.R1.lean
- Fermat little theorem (Pierre de Fermat, 1640), via Mathlib ZMod.pow_card_sub_one_eq_one, https://leanprover-community.github.io/mathlib4_docs/Mathlib/FieldTheory/Finite/Basic.html#ZMod.pow_card_sub_one_eq_one
- Kernel-friendly Nat.gcd primorial and 8-bit modular exponentiation pattern adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H4.lean
-/

/- Fast pruned verified certificate checker with greedy cost reconstruction for Erdos 1052 H2. -/

namespace MathFleet.W114.ZeroThree

open Finset

private def primList : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]

private def PRIM : ℕ :=
  62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445

private def P100 : ℕ :=
  1267650600228229401496703205376

private def BOUND128 : ℕ :=
  340282366920938463463374607431768211456

private def MGREEDY : ℕ :=
  18446744073709551616

private def M2GREEDY : ℕ :=
  36893488147419103232

private def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 m
  | Nat.succ f, b, e =>
    cond (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (powMod m f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m)

private def isCompSlow (q : ℕ) : Bool :=
  cond (Nat.blt 1 q)
    (or (and (Nat.blt 499 q) (not (Nat.beq (Nat.gcd q PRIM) 1)))
      (and (Nat.blt q BOUND128)
        (and (or (Nat.ble q 499) (Nat.blt 249001 q))
        (or (and (Nat.blt 2 q) (not (Nat.beq (powMod q 16 2 (Nat.sub q 1)) 1)))
          (and (Nat.blt 3 q) (not (Nat.beq (powMod q 16 3 (Nat.sub q 1)) 1)))))))
    true

private def smallComp (q : ℕ) : Bool :=
  and (Nat.blt 13 q)
    (or (Nat.beq (Nat.mod q 3) 0)
    (or (Nat.beq (Nat.mod q 5) 0)
    (or (Nat.beq (Nat.mod q 7) 0)
    (or (Nat.beq (Nat.mod q 11) 0) (Nat.beq (Nat.mod q 13) 0)))))

/- Empirical hints only. A positive answer requires a proper gcd or the sound slow test.
   Missing a Bloom bit merely retains an additional potential prime. -/
private def w47FactorBins : Array ℕ := #[
    0x1,0xc35d6388de54bf9a5ec1074fb65d90a5fd,0x71de5149069f94857ed50c89c2312ab2572cdee22718987bdb,0x19150e3ac574bafef51b4f2350a4af,0x10ec177cf052f0d1c4aa8f1b,0xe3b8c0c49bd03705ba56505633768a55be4b66c43,0x2a0383b23260cd493f664518a97858df9bb530624b28315,0x15ae1a940e58ad514c987dcafa663f711ccb1bfe36a93,
    0x18cc566d031dafa1,0x7c5a1a80f3df4cb63fdd6ef80a54ae7236d372edb16e3,0x18945a095fc196724c99cb4e3,0x2547714febcc58f35a0525a7234851a4a06742b7aa395b,0x1225ddbaee5bd54ea814350b2a3423f,0x95ad7e014cbc0d45af23d5c284e3f,0x1d90994d24368a2ade5ec98011e3cb101df25fbd,0x9d50f2aa3b04f6f7a1e06ec62b61,
    0x206bb63ec5a732e62765377fb60a6824af7197cecb5760520e242a62f,0x62169123760f5426a5fc3a99d9cad5289decb5e244e88fcb65a9,0x484083da9789b8f8d27a4b7d952bc56e0cb97b5,0x1c52012d9a95ef4031457c1e451343daef,0x122ddaab0a77bb9a8feda16332b5e6b3112886baae25fa3,0xc42cf18bb861ab27085bf44e12afd2c001,0x28c816cf17395e347610ba22e40558804b,0x1c70bd5fc99abe42521d7894408c0dc266a596d7f1510a2520d7261ca55cfe303485,
    0x8d9c31af3f7973031aec34432e6ef400e1227f279ac0dd,0x9bdc32ef5fc0cade4074a01df763301f50e810ceb,0xff52fbe1802239087ff05aaf1b241d091bdd,0x2907d02405aa00c8d62f14eaeab7717b815bcd62233b4560e359,0x4856240cc02287e139fdbfd76e6681,0x1103cff116a028b00b1b870a94864718378667b,0x4b3cfe7274b247e1570f029838477,0x86859ec8f2f9c962c9d1ad3a2188751354e47f445,
    0x34e9ef95ed4f857e7f5e3bdfdd0a11ac3df601af81f86145,0x785fafdb025896c8d2756229790ab,0x56c0fb77ada8902627000c8fdfb5,0x38a10ea569014c9e6e617917692773aa819dbaf,0x17f1f5cc23adb76e4ec61a8b0866b3de7e051cfaaa47,0xbeb589a09815b67d2123060a13a3de310a8986967e10343a12bd9,0xfb078aeb336252bddc7e373132de7feee9afce5821a4a9dfe981df46e54971,0xca9ae8410403ea3b1eafd7199f02e4dcf3aba946df4a9fe151,
    0x446b7613b9d157f95ffd9,0x1bf0fe996f685a214e3dcff3989fe72564453c995ff,0x1b8c4ef4b9b05f4bcad82e72d814cec5788605b8268923ab7,0x23ae8836fe5bd95634d4a38d705dbab3a3,0x1ed140cb6da0a0883754849a86fd035bb9fc2844806c71586286d11f26eeb3,0x29e23212c1f0a2070dcc5f01bc015,0x36fd4e0eacdb82ad6d268403663842286d9,0x600117f3e1b97c67e227c1f6ef013575,
    0xb125d4ed188a4989f5eef66d,0x65eb2957a5d06fbc7705ca967,0xfc227478e97ff88a2300f7108200130a1c48bb,0x86ed3ba2955e7e9b343e12fc35db,0x38020b7b4f03f513e411ff8c2460cdb6eab87c49257cb0bf325e539a77382a770ef9cf,0x26189d93be476a7465f239020f4c471f,0x78588a9ae176e7412474acc303,0x8e0609729a8d4547efc57e974b1640d93a1a32f,
    0x51a069d88c3c9b0bcdeda3f0d361ac623613023f2e0ff9b59f,0x12301645b748131e355aac894caca2b,0x1e74086250132c84137d7bada1cd88c92cc2ce0c9cb0836747ac6585,0x1eb52d9eaa17c4763a8f055a252af535150b2a8f,0x8be4cf478c7a13adfbe45a679bd21ea981e018de3983,0x214469af4905ecc91531ffb5e971be3cfe56d53d272db7,0xb3155327a5fa8b39cd7c2eaeaa89,0x10e8f87a7f53fc7fde5c6efa3b8d1831a6f25cd37,
    0x31f8f02a8ab8613aa84884df,0xec045db6bc980ef28ad2f,0x1167a048ebf0ea88e51b433f88e56e9f79fc5cf0563,0x1344d34602576bf137f56d86536b0cdf9cbbf,0x213c115bbe8a137e59e2cc0b373f9ce6675c3,0x381cd38e6b43ee31d8a430987c4c68467dc7627,0x2bedacb8571e9e06bb66522ade1460138b27b3,0xa6f48ab04d7d2ef551e2696d56ee7c4bc9,
    0xa13067a7726a73a131a2b31,0x274ec1de1fc51ab059fbe26859b04caff467074ffb1bdf7,0x284d04320f36eba8e82b50ebf4cc24b7d1078aef9d7f0cd5,0x6c32f0e0e1a0cf9ea7d7b47961fd8745ed,0x163627c6da8cdbbc7cfb8aee6baf8ac6ef1b63,0x262bed68915a829765,0x1d9df09f7cbab26f74ee2e95167,0xb7e1f6e5c5ae8deffa69f6d36bd56cb3a8a03b8678a57b,
    0xd14e6abd21348c40a29d3d9dd4fad8bfc70f,0x11afefe8cb3ba094cbbe8a19a8735,0x3efdab98716f99dc79b633a42264fcb687cd9b,0x2dbc94bb6169e51bcde3fe114b73f84e083f2e872c416f,0x1c4a304ab0ee455c0f297aa9a679177afa2c7,0x1d4bd7d9b50fdae539d9ac08fe5,0x56f31481f25cb2ad1f5f3b7551294152c3d55ba61be3e5891c47ac29285efd0593a3,0x1b4b085b616e5c9a0d6c4caf865bbb55c7edb747f95edfd86d0365481e3,
    0x21020412ce6361a1178063be2c0be823496effb2f3c0ee3,0x208c875ad8b08eb32968a5d2751b4d6bfe558f4d190ad0ed2f1739692e587d973c4a8f,0x2227e456ecdf34a1eea5915e40b92b56b9f1041d55ba513,0x26459f2b7328a2929e218eb9bfc5bfdc9189adb8841,0x3e696a8a8fb203825961d3dd9ffd798903f5,0x2286d3eedea76367da8d2b5ddbe324e780cd,0xbf56d08d308868979c66e2938644ba3,0x4d9dab428f1d71e6e7695633cb9e45ba4d,
    0xc27dab6eb731764cc1195f1ef074c6d20cf3415da52388511a7,0x5ac8045a62cf20092f82e3acc79dec411117bf,0x2b14c709f70edf1ac7dd854bf24f65,0xe92758f8f246e0542aa26d39ce188488229f949850f5fb7,0x22c8e4f47d3c24af93edb0c805ad82dd60f98c5,0x8c3e943e3c7e034b024da8fb5caa6ca2f87f,0x332b5e800cf3ba9746635fc0ca35b81ce37d759279b550aaf,0x157f006d3ee9418fe17025b93c9,
    0x54fc6a879c634c9a80686a73d06e346f,0x15c6e639cb5b9b47c9eda254cfbb4a10725c31f,0x6c9091c611365,0x3d9b08f7bc057ce462f66dd328de5e02f2c3d19e6a0a8b,0x3b02a6e265a0b73e27e037a8151ff3465d,0x1b2a0fa48e5ea892f9758e28b00ac48378d9aed14a5b,0x422add5d802b6385f241fb79,0x189d1f467f9e36541,
    0x1a9c487ce11bc5e0f271b931d90d7a6caf3,0x5ca39d86b285532d6e52669cea31c8fcc6d41b6fa3707b,0x212c399242e739768186ea3b223b8513975,0xafbd276ebb2abc4e0a29504399f77c9e1e1602578ec17,0x2b1e956b73e9823db6741e99,0xbf6a2669c29886e410404a21b16ce23d,0x4066a431e4db7e2f5,0x158d25430da799b982c98405e4afc0d28bfa3844b,
    0x5d843f11ca6264accb2d5f1cfc4113dadb750104bcbb,0x618ca238ddabb3679a8a09ca5,0x17e8b1e8a682f553240533ad7d86e58c3edddc27996fc803d,0x18ae8f7503be0c7c15e0c9be9b40d41d4e7655,0x30cd9d326ce0d28396cceb2c7bb52482fccb62bbe6d317cff,0x67e898a2a89012de086b46d6b33588367,0x33736b7948fcd513e554add8cf,0x9bca98968ce666f4d415ea1469ae2b6a66e2a5ebd,
    0x56df1c175c77551990049,0x7ff65e0a3b8281481e1ffcbc23d28f,0x2ec774e796e711af9ff2d3a95e24d5bf1f0017b1cbb4da3e873,0x321debd3ab4467aacffc49623f6eb7df,0x157da952e03be0000982ce577d1bd83f8933b50acdcdb,0x98ceb5f19face966c87c8f1b36202441d84e5,0x55eecdb2d7d6acba9e33dabac0a1f9806ddd2d93,0x14e34c79670f8b5836a1bd9fd946f9,
    0x4096fb24b66a61e205fae1,0xc7da7448648dafb7a8e6fcd0ed6f93017c9b,0x158269663355cd5432ac817e0a7443556a068b,0x89cdcc4dff925a599a2faf9,0x1429b7cdcc6a1c51f,0x269504e072ca759,0x97db9d42f53361196fa055c8f6d119d9f12537,0x600fa41c3bd9e789dc04000d54e008c2452f739570ea26c63,
    0x17426f2297d1c0949d2268253f7a218690d675,0xe25eea044de8b6734f53541389721b1,0x106d03fe5f6726fea35af65,0x2275739c5412cbb51c9e93ddbf8f252c0b03,0x499722d0392bad894249a52b19052d52ec8d51,0xf7f323ebb4fd2a22b91d88085b,0xe9d9fdcf5aacef681a1f26e6480a57e81e4c4ade77,0x8a1c5b392883f0e2ff1f67eae0bbc5,
    0x1b2910e4ab0aa9a12affc39,0xbed8a2cf0789aa5371491cfc69bb4b9d62ae231655464eec159a65,0x190f9a541b4b0a29a19b533016c5106ef,0x5f6d7ea4bb3c1247ad814060f,0x12304b2f391c21cf40a9ac623926e77ebb5879baad142e5,0x12e54188fcd846918b087053807a19ad1,0x9a20f260f70e2dfca25392038faaaa75e284e0b,0x522fd80c82d6f9f5d97e53b41b,
    0x13ac4dbf8d1fd3139a39fa2ce37ec293765,0x753f5740c2d6ff21673b2ab18f772159,0xf4e47a733168c8e814d,0x3a8158d2ce34b885a843ed7bff175d14268a9adf,0x8dc71a0a83d77e0bca985cf94334568cd9e0849c88f5257c83d,0x6516c717681502fd93d2095efdbb2f2e68282d,0x12e1fdf7c746819fe43e346c2b00bb9df75699d5ef0d0fab3,0x4050e1c7be0a9a5cf2bd8b19e97714b92fffe3d58137,
    0x16389e175db74c342f03ccb096038fb18b9f35dd1b7ef30a91,0x27bf26f4edc660a05bc4de65eb26b1e25,0x9fc360ae2cb20e0be282face6f655ff8e9,0x2af1321407f1c47ca10a72729d784bb233e2d234ff,0x54409409fa66738733481a8c88a9efbb6846e1d4b99,0x616ac2243aee9a5711c3e43d4bac65ff9cf5d,0x507a76122846e60c4fd263531816318a9,0x309d21049db345b15a635b302263f93f1a835,
    0x25130062f99c98e4fb36ba8e0fa89d9,0x855b13fe5ee4ff21de5b09dec49,0x48378c7eebef02b2eff50b64c3a322f43,0xeda718d1c82977,0x51a250c58f786e37984f0cc363a1e4751493d,0x17a03928419690773f6f3aaa4bbd6b,0x1230103a6bdb59e3cacbe368be88bd855f1348c59ff84df77,0x1993285de6e7e37efbe1eedcfa4b4844c3,
    0x1fcd36b730d124e25e83078ae442918caa68f7519ed434864782b16b,0x4f4be34607989e32977f48deb6dcf84b5b,0x124cb274d08203aa3092e3d8d,0x3098d710313656cebec6a4bf4be7df2ca77ad,0x55ee68d1baa0f6b20c2df6ef7cb97adaa0019540b7b1ae81eb,0x2253774781dc4d632564ec97e4eec06ded2f,0x174fe38e86b9e40e5e87,0x26bd0df6fb26092a810ab76e574e91dd,
    0x1349537e756c33a6671d31447c5a6bb,0xb196feed90e6470ae3cf59f34e5fbe9d89741e521201296a88639d9,0xc07e65b162bc87d4cefc9a0ecf15558f8b23e7cad8cb608b5,0x8f4cb170bf21859ea4195250afae1,0x75b38e81b7f34c05fddce7c310e18ca3851,0x18a81b5e165f94027b41a41db7b3b,0xbcfaf2b7de1d08f36c6a911d7205e8e38741f5,0x2a535548da418cace7e6e55823b9d677ba3160f4e7c3,
    0x15ff4b4ccb6f15867a87c68731f5adaf0797f1,0x6a905124b88d713268fcdd7f822b331,0x90502326ff6bccd05f,0x24f51d374af54d882044e839aa1,0x3f4e00b0c70d6739457e910972e846d27d3a772b519,0x6ac7d8a047d18e7c5490137a02e5eecb81b,0xaf5d76720f3b75afee0857c9d4a87445c37b48926dd7d4dee1db,0x25b3593b8ce9,
    0x74f317f7fe04264efc724e86293597,0xbd9d8796c98ec5,0x62355e6b1ffd9ccb117e1,0x1bc027d60d26ecf740ceaedf80d9535e146466b85,0x3a85778dbbb20abe82542c614a89db6c9d9f21,0x1940eb30d27e639945a18b98778206eb5551cc42e44a24befb0d,0x1a9a8b441d501d1046de7f889469,0x25cbc1332de7988a6ae7a1a82652d,
    0x21c77f02312ab7c46c12b0d61c8280d01b,0x27ec0107b6349d88bf91156011773cd03ce827e8f10869c124b,0x3dd8603c7cf6f3875019d0ac8f4abb95,0x20106685978c5b8456fcf5a76c6b36bd3569b87914ebb1381b1c1195373c43,0x12287969663e144d36741b781b916f38ecf9b88861317,0x1635003e782260f22d52be31fc811de529f12f1,0x6e4cd68c7a67f08857aa33efdeaceaafc9,0x30552c6dca6dce0949842df164f75727f660b,
    0x4ccde67a0d26054391fbdb279d75391094df,0x6fe285ab1319be3f325ea6878929549,0x1d1294b7f0368733b6e7b9e9a3eb94331fd8af920488064f,0x4e38adc53915bf93cd16ed5592513ad28895f4dbef1ff51cd,0x35d2d855be6802b221e443ce9df78273c4f,0x12f4851fe86ec410e1b2a3db8772e96d5ab6823cb17,0x6359c61db83ec4e73f31840bc035b6acc125a8091d012b,0x1009ddfeec1e5cf81ad72ddbabf2ed142d8cb3e3b583f734e6b,
    0x10648a0f4ff2f10224b14af58a3f5951b1,0x385014432185c80829,0x123b309c33c53bf3dc90bf19edd676276cc972a6f,0x690518178e823e57d8c642aa16a15b,0x8fd847a998f5dc340e0c9be5c862b,0x6f5336e8409de99a2c635c67fab,0x146869845bacde4032b7befc9fc0e38431,0x11941944ccfa49357eafa3ea686b42a583101d7,
    0x1ab5d1b6bd811d00f518cfb66c4510c72f9f0fc221,0x40d36e7db8ad2e2f14b39f1a645cb0d4a79e93c8b8821c998ef973ac7,0xaf6b59af0ecd329366851245dceafa419,0x6abe746571903db8f8a5e6c7b6f4f0ef7a0c3a45033123e666e38d9d9,0x7a4801de2e48260eb32abeb1e058f62492d9,0x1015812eab5820e95aeebc33c23884b9782d97,0x12450daf321cf79d46c32a43b14f86e76433e55f258e5,0x5fa67e2073dfc2fffdf9a5b4d772a7249011641d007,
    0x64a5de41f357dc9e632ede439943eed866e167322d1772e143,0x2d85e3b687359ae53fa079bd2a95c37a2672ae282f,0x1]

private def w47BloomA : Array ℕ := #[
    0xb6285b9ba3d6b948f9f35f9008cb196,0xe29d503adf1ee8243a85db6cef489df7,0x71cd3ae0429c50806b4fa51d3c08a050,0x3505f4b49cc800bc30d939f5ba0038ba,0x3f140c012e834ca50693de2d16e3c010,0xa88b521caa04ac1c9f8d85989d646289,0x876aa98616810deac8e4d6292b80de4a,0x1424008e6c153f148edafd030a80f5a7,
    0x8b3be996b88f551c9370cc3252fe2cd1,0x8295744c792adaf47b6c167fc09927af,0x22893bbd72448c63c60f6b3ee2a6721e,0xde63d0418c1a9414c44235f00d61c3b,0x1fd7aba5b02713975416fa0fe0b84582,0x477d001a1cd6f713b5f77996143a3bf,0xdd89b7898c03a44ea65ac049b311541e,0xa5092b5c91a26adaad57642401107103,
    0xb080711848d65e23882761456f0cd8d7,0x807e1995195255c804811680c3af2b28,0x50ad193400e6e869336b5547c0181fc5,0x917e154de282375610cab0888f022684,0x548aac145a210cba63ec80e5399830bf,0x84d51c18ff1b024497dc61098396823,0x28827fed96eddeb4ccf6cf06b490a887,0xe804f07a6c01c1888454e122a391a66,
    0x8631aa905070d241b97dabf024956b40,0x2291fed6fb279a2abe4060f9018a56ea,0xe137c95727bfa163400085fe2ac95315,0xc1a100bf2121ce07147743cba7a0b744,0x1430512dc294c6161b518926212024cf,0xce7539fc16a0a7273ab059d90411fed8,0x518453ed09d64f041ef2c0fa1570a861,0x87793b4745a839c0fd8c61dd55ee17fd,
    0x1cb5a61858a0ed426cf6d191d1b64618,0x28e038272f3e23d85641ed2a94889ecc,0x61665e03676a916810831d605982f81c,0xea1a8111978599f0b472a0434caa703,0xe5f7beb054592560f942f3df00801a02,0x1c041c30059547212c1e8049593dc20,0x546a1b8bfb3e973157ca9e2c3295556e,0xb67b0fc2e6e1c2b374564fb52f9b9d65,
    0x42097cf12e9d1900c05304d877091430,0x184a0c6a927d8769cc5e9581adba8db6,0x36a75896b819a0f92d02ed19551418a,0x22ae664303b5d90428a24f0514aa3233,0x3ffb3785cc502202847a66338b767696,0x3c74472e35bd21d9dd8a1e1b69fc13,0x7c012ed0b054cd689368b345c14a668d,0x5c74da035aea5160951ade613cb01eb,
    0x40a460b652debad6341dabfc4221512d,0x80f37a03c1ad2b8bc9c4d32efa8ec595,0x45b9819c78d4a50ae679795105c5e2ff,0x214142cce4a9fc4c2d7f689494889006,0xf64c1fe8bbde6bc3fda28a7a83ce8c75,0x20ee8d1f16d3d969a20a9cc02c620612,0xaa9c362b0a4c99900dedc31bc149376e,0x5083125353c629e0d85944e91c61fd34,
    0xb74723ed0c4203528c931ecac35ea5aa,0xdae5d12bae66f51189774968dcc99855,0xc0d33db6463868ca52654c8b047ee3b0,0xcdc98d74d30f87b5beb24f419e76867b,0x921083af9dcae6bc0c8d20d503114e0b,0x93b75891be87d31a848c15b612f97054,0x4f1cfbc69bf94c317112287755265a46,0x4acaf554dd82f795c48ac82e4360b061,
    0x54c25469a06e49bc4604a6ded068156e,0x164e555e75fd5ecfb101b25e0a990900,0x1b3ca37bee358a260c64c3f57d3ba380,0x4e596415361d4c27691c2355ea194430,0xb6c0b8a0f14f08ac5a79ac8459f889b4,0x622c85dab8e73a09c70a4157c929c1c3,0x5572288b4d111c78295ab21515a53cda,0xc0a404cf511c7c18f056016807500475,
    0x685645d8bc15f2571cd3d5a84788f98a,0x63076d26a1f42c558f56edc9621f9ee4,0x18193d2eb2b4addd1662ced3c63a7eb6,0x8289283f0c9a06e3ead1069bc44d5790,0xf906fce7823b73a6ce92cdf86192d381,0xfe4ac5579ea8020817a6a23c9a67d60e,0xd8440663bd347b1e7e33eebc8723731c,0x6ce079c8039410eee0642726dfa87ce,
    0xa40afd967bd893e1354f769e8d0842ad,0xbb8cb424d5e8068850d1889800f225d,0xca22e86eb22a5e5d4ca44ec660b04496,0xe9147a255420fd44fc418ddc38521d0,0xaf7d568cba9a873019a4e387657317fa,0xa2e4c6a12a02262317580d10d9ee086c,0x6dedc4640fc0e02aa48844f31aa29b28,0xe3ba551004404951e42e6292600902b0,
    0x21880d406b1445dd1896815c3434f950,0x5f20828a826b208a8660202d04b3d540,0x73a0afca1da0a0244967681ab92d8c3e,0x600059a70692a020688a9baa900b897c,0x8c2b28a6c0b836f12c2c52249329833,0x14249b22e0feedc279a80c1cb1551578,0x10c51ec3760c5894c6475de5d72a94a6,0x44eefef2fd941ca045e394416125835d,
    0x7a4c200316d8b10aba609880c0835600,0xc86e4291c99796aec2d47404a2a084b6,0xce37ace6dce08215952e8807f243a965,0xb7237122b726b7c09827fac0311ef577,0xcdc8164ac152b3814d6934dce7231bb3,0x9ece684326a49623d61e43c50dca4c48,0x603860aeb96042dd9c8eb8c0fe5c64c7,0x43cbe63caddc8bdc01a548fb0f917dd,
    0x7fa134c42f121180d6859ca8a0a58582,0x2248cb79a5bb67bff2c494869ca46a6a,0x463a7031bfb896278b51a305b68f556f,0x6c9dd4b23a62e1bbdd0a566cb0827a68,0x56d031552dacdc139f592a9c29903448,0x1e43e1a094f07786d9ee655cdf7b1144,0x64cac7206040868bfa05c1a2443936ba,0xca0074035edd1fb52ad67fe5520af9e0,
    0xd3f8c42ea330ac1198812cb0a1a1d204,0x592f3f7341296434021b00b542908da7,0xea48600f457c4a85c1c264e1826944c3,0x386f56872e0b21a5389e122350e942b2,0x7977eaf176986e47577e7c4fe129956c,0x7fa60a06b08e408cce72ed266c12801d,0x919a79d406c00b6038e01727e0ea3c0e,0xea3062499734510a80958b5c492c327c,
    0x96e0a36889c3c2564c4aaadac437ed4,0x19afd784314e946c8e640b68608cc149,0xd20957d4441a47c98fa4300d6048bcb1,0x870d0177cd6a6b6ec1b7936b4525a376,0x8462934b66b9d8733e46c391bd223789,0x6ab621bfc42c4d6796af914b34760603,0x81db336fe61f41a80c67b105af2f2e1,0x2a74be120b1b462612ac7ffd2a091311,
    0x6d193933115009d1dee94911690105a2,0xd40eca5df619d2770f07414d4f8341df,0xa80ea21192445ae75d92340039c01801,0x72fbfd0e9754b96c0342207215e4a204,0x271169c22458ff07d5632562a5fc4a13,0x1cf4dc9464545a03ae699283829ccdd3,0x7a3a2dd05708e08a370804ca441f030c,0x473146d99aad27c9473c9cfb62ee4528,
    0xffa291c91e09bed057304208e60e7e05,0x22ebaa0bece7191a2564beeea0449982,0x34c6863600344d6887adade57d46cac1,0xaf30580b558dcd9a50baf7dc08b007cc,0xcd7654e411e3cb9f7599be384216219,0x6a20996ea04a89b0aa50c01d642aea91,0x37a947cc7083ac8908c6e58a9653e372,0x5092d7962a3244453091b808b1e54546,
    0x690e8377e02719040009b1ed2a007379,0x66e422c0701d1c8b0bfb1368f45d1002,0x50701eee53748b12ec49502c1a849177,0xa4b2cc8e9da5af4e7a46b9ac27224c19,0x43452dae9341cecc4b76bafa309271d3,0xc0f78413da50a28be9173a41accccf68,0x55a19010849a350e0d99895ba1941011,0x1325089f0ae725358ab687ff2000dc2,
    0x754b3719b35fd521986b94b3512aab04,0xd3a12c2c62ddc1c006c75fc097d9b901,0xac24358a8e8d90b09284e3008279d66e,0x34a5c410503be21014e9fd0b31a4738a,0xdb2e6ac28db441e2f44157e2385b2ec1,0x6a11df942fc21e51652b972fd19e204d,0x21607be6b72acbc063325b7c6da8a937,0xdadf400d29fb474c42163c858ac8da86,
    0xeed245d2e7252ede1b10b7c871451414,0xecaf76021c2c0f69b1f42c30791ea034,0x27154d3c6363b50a02db3cfa016762b1,0xc881011e43088d68167d3b7001d98308,0x628dcf2d1e0418ce3f0c244c8164315b,0xd451c0109b506f386055d85ec63f3426,0x7f294b825e387a80842d21701a61e9c9,0x50f9e528c22422694122fa5cacdaf35b,
    0xea9ad0937dca56c0a526c5b9d2a1f500,0x1011022cb93942c71a10574fe0402199,0x490c42687890754f03a7a14650586500,0xd146f4a89905c2181de058fa0cc47f90,0xc9544e8382d1d54b10d81148be570a93,0x31b084529fc4768409c8e820e8b0ef0f,0x3ae269ced1d4acbb092b08282e693161,0x827036fc78d2f059db022335aee4ea1e,
    0x7c230b23d6ecd93b135c191cc118210e,0x858938094722431338401eae3d27e70c,0xdb29c84ac43242dc480d5d8093f89422,0xcf8e248a93fa80b123e24d4912083471,0xce20568664d4a5e75c8b97acce645b5c,0x23e9f53cd434ddc0f19640d8cb0febb0,0x1497d0a2a480b3c5e9e1ba69c9179a63,0xe73e8d9c91ca6a1d15c10890bc159e4,
    0x15e70c18ea09a715951ac9eb322d0d30,0x86a85d70aa87ded0ae156c3bed0590bd,0xc7a2a07508046b2d48c90e900987c0a6,0x1e11a105a0cbc514d0e0245e99ceb98f,0xb8244388009c3308f0485aec695ab141,0xe8979ff8d00e73f8886a503a913eafb3,0xe2c4eb7c1d76e1a7c3cb21e19bcc9fc1,0xa308ce5378c4d3993afa57232f748909,
    0x4d74e09e96007562d97cfa5044659951,0x4b175a062dc95b7bd5ba0639c296c2c4,0xf9460829f438280e9c6e9da193370ba5,0x20ae60b571e0a066530e68a185173737,0x6032b25da94cec86a45727223364b98d,0xac6459561af80082f80e06371ca5435a,0x318e6eaf19355ee0103a0fe509e5a683,0xbd0ab079b6506a5b74c21fe22006a0e9,
    0x6a04c128d56093484618c1056b0ae809,0x95c408435dab1aed82db5e180f19816,0x1441063f2ef5b11f492fa2e55ec52ee9,0x6b381b38fc330ccb6a03462b422ab4cd,0xe00b4510b584c6ffef9ae0780760d420,0xb03cd71dd9b1c33a88d5b403941052cb,0x70a4c174d671afda8124b0155c7b564e,0xbc6eea50138931312fd0aab87fd85547,
    0xb6309447b7f5b02a29772005fc07b2a2,0x8b73a0c04f8647248481089a0b18200,0x37a0550420877ad75d06fc7aac3c0c4f,0x8f7f9b90f3542c6cae092b4d33d5f38d,0x6ef626889cd00d71be2449b144ab6804,0x17404979633dd32a21fd705c3ddc21d1,0x3ebec255bd84b82e8c7a7a8a24f8ab74,0xb060adeb834ebd91ddc2b521c0eeac0a,
    0x60df64c0cf60b4e08bee3d7d1c9c98e0,0xa3e5bf34045ceb83fbe732d6d346172a,0x6ffdbea93d245120e7479496bdc33f7,0xbd8a0503a3447a610f04c1bd5e289192,0xceb911ab03e173512944b5b01ea2ccf,0xe60f4f063c93854ed40e207169e094ac,0x77195586e49cae8189e0551320f4dd90,0x9d1f0899dd06439e5664b75dc57018e8,
    0xf8284bf1b967cef09380121817da6dd4,0xa91cc23370f04cb575cc5ca4e97f0012,0xb1028d652c4e326e10491b241a284df1,0x97247288e2f8f7a72006c973103615db,0x540cd37160184b84269e35306f69afa1,0x82e6cf5e11cd1c8a7129aa022c4420a0,0x5aa0056215521551bca4a03d53b599cb,0x93188677a9898a63d0f664b45a8d6435,
    0x367456b42030dc528acbfed3414eeb25,0x84004030e82b4e4ec44f968729eef511,0x30b9860a5b943d25183d59248824d6f0,0x58fc30baf0943583810890b2a075f63d,0xce2dc472881d0858e05c4db9af353980,0x409b61c8098489ca8831b29d4d902af,0x726b034d1661b6cb05b058d644ce259b,0x236be31369f0603444cc73428c0d8e33,
    0x9493545cfe3235fa26e02fc7d1d43d65,0x9cc4cfd0292b2e4962d4020040d4993d,0xcbc1ed39298354c56a0ba016ee346092,0x410e935d41abb8009c9bab7aa3c30a41,0x6b1adb8776784481372521831dab4ae6,0xc191ec8e91907e10fe3be34921aa2784,0x539b3926830360f5c013b331461d3d8a,0xc2c143f6cdd21d84e9c096490d3f1424,
    0x949862ab49569106bce284ebc8000767,0x6ce1445602628960c53adb2899ae51b2,0xf171b289ec29af1823098a4c76882715,0x519b0c381506c9874fb9008341b27681,0x82a14ab8f3a31424f2cae09bbac01d39,0x23174e936e883892d62394eac5b138de,0x2114283254c23a916936cecb3]

private def w47BloomB : Array ℕ := #[
    0x2b828bcea174eb838799990485aeb125,0xb49f972a1207f0e80f78688da92a2ab4,0xa79ca33058ac1d3e2295ab0490be240d,0x21d6a71659b763ec10d1c6a499a335a1,0x25a5f42ac3382ec90410a25b28cae608,0x33a912d4102991193b4da8467b63d51b,0x13796d94f07d71d423091f0b5933da19,0xa4c6a325a7f6db8009cfa49d8232a61b,
    0x80a62b1b0c020742912e12d88c4f1b38,0x7e00d86201a6e7402d7516092158606e,0x1f191d54789198651432cace40175196,0x68aa8be370ffbbab5599241d84516825,0x1637949528dcb1f7d5ae18a844b11b1,0x10152a05dfcf51de2340f0e32aaf5c3f,0xabfe4c57b6f13460264ab396e0f12b68,0x6d599470f35df900d400ebe8ff316eec,
    0x3e8d5070bd99fcda87e8c2f2655a10a4,0xc43c819562fc0b81a9c3d5916dd01782,0xeab477b38b292175a44a92a92dfcff45,0xf937a71294412bc34d29e04ca3689516,0xce3c8b462c72090c4d2582a03a07eb7d,0xde2c8a61c411ef87c400b8ed34bc75ed,0x8b12a3effd59094cc9365095a7c01441,0xbd450330016f42da78df22c6c0543051,
    0x1b5d0ad410843e4c5efd6661529a11e0,0xe4a1cab97157b205c81e3d8714e764dc,0x6ab8b6ee02ea046a13e5e3104ebee23c,0xbf42faaf2ec1dba5223100f44ae66d1b,0x362b1122235e860ce03d2563c9010e10,0x42014034f8240ce4a74c90afe919935b,0x2886551b6b84b37bba95781bbf1d7921,0xa7689443908632a053ccac4f21581e8c,
    0x653f748abd3a986400c6b1e51307727d,0xf85aff96f9c73c821b0078061a364387,0x806f192f82d03b17206cf9aaed31aa68,0xb506672d498c60015caa161ceb742d86,0x44753206781dd0cfa498eaa5c984585b,0x380768016098555229dae86694d89324,0x95ca5dc0764eb945228544570257d0aa,0x19b4a3d066cca261170008c2ec8b91d2,
    0x5c275f06ac4227e20b1c2adc082a9fb2,0x36749a5b5d2634fb12a7b3865b98d8a5,0x99acd3c44066510e41801d15d42cb561,0x8c1f72c6c9e81044910103cc1a7bf625,0xbd9d7a3c16da967860f265787cec326b,0x13ee06fcbc0e7528836a8324c8366036,0x701492cfebe2c101668ee0a62183bb64,0xe1b8082481bfcb0a8bcf85a89e4d2185,
    0x28b61b25d92825691e462323503d44bf,0x2d9b2b6007bc423ccb3fd9a2000345da,0x41a48b74363b363534421e46cfff474,0x6641f32727293205496d5a02d5aa0112,0xbee851c4dfc165c681061bd474f38f5c,0x5a8452a3a0e806ddbaf3a855ba99ab56,0x978a708c74bbdd5e4be1729a40da1258,0x16b216eb16c4064840000ae339a60620,
    0x632821a0d984d6cace30aaa75978e950,0x74bdd0ccc1e72c3d9ceeff82c398c241,0xa439e784cb471252a06259198995b108,0x2d1453e15f0162c13444b4cad6e17b66,0x209148d2738810055eda9d8cc2250e52,0x5236e046a5e5a8495409925062ecf441,0x398876114f5df34e732f7d5f309d5f44,0x5322b6950151917d0706a8d56d8a8d0,
    0x23b6ffb523eb58572f422511ce7da94d,0x6e63124052f8e21a6e4c364b9e7c900d,0x959f606cdb2c2471be7d586430bd4755,0xe2fdd910e8fe58019e8965bda5862e88,0xdd5d95694c873087a334288e478c0686,0x2544f6226a08c6711a0e08ad8162380b,0x1963205ac8b35472aa3d68c08ae01609,0x2aeb580b86102a9a51dc172c00d2227e,
    0x2c57c2125f766c110dc1ba9937103157,0x53176e9e1841bc34157cecec7996bd22,0xe5ed04faf2a5c1aa84206692421a79d3,0xe232a3d9b8b994180ea0e21a1889a543,0x1d491d24650b864d12f5dc6e9376b988,0xc848afcb3fc9d824d760e540df63152e,0xc3e01d5c793a2423005a63d6135c017b,0xae504ad489ba694f002ad51d8be12734,
    0xb2a72026e0989a3ce4cb911c11a8c429,0xb451604915f0cc4cb6a3301aff53e651,0x9dc1cc048906bbd5aeb911825914692c,0x827895fd8535b70e1949b087a03f469d,0x344c1f44648401403954f3c6b48454a9,0x901924dd09c39e55c52745486842c995,0xa1d68b7efdcf5d1297f26cdd460519de,0x68cc37b40ca5b6620c4c52e54835f9d7,
    0x46499434088480c2b900852a72cb55,0x29d2c5841e83ca325ab27073c6bcc00b,0xb04543e1e9a82c1752882802eb47282d,0x5cd53540a594c80cbc74498bbe03e12e,0x54440c862952a8f080f42592d5094961,0x47cd005c00bca30fd84e51b113eb2ec8,0x147d033ecf5bc21948d585f980ccf511,0x85e5a04a0c26508861299ceedf9dc2ea,
    0x48de3002e03cb5ba2ef9d023a1fffb57,0x6a1cf0a5c8c17c55e7970050212e8a35,0x1016e390577a758b1a326fcfd9209b40,0xbb4fbac0b16a998560d35d9559131111,0xa264306570a026070632926cce68e32e,0x659d0c86ebb3d505615212a09f66ce9e,0x4404254e4b040d0ebc6b18adc9401001,0x18f731a931ca0839490e6fa677c0ad98,
    0x1eb9401d2a782e960073e51648466081,0x7f484a50f6ae19ccf8153ec0d1ab2e71,0x5430699afab215b29812d89db54e28c6,0x84c6a489c60a655f737fd138aa54600,0x7922aa88491144a5701cc90b83aaaad1,0x662a89a4f8e09d46b435e5000db66a5b,0xb86401204b254b8ee22ab970949190ea,0x488e712b962a4cd933d4c6291524146e,
    0x913d3b7f7b5470a087121ef9c61a60bd,0x9dab0c1c89a794d211b98984bf2935cc,0x7b30e887e90f755fa54742c7015e9626,0x49050b1e48f992404578bf43c93dc86a,0xf9c6ccd4105b818d9c97098b0409cf20,0xe361168c4469cd770ad2fc0d5f678ca0,0x3b7f3b98614f5208e3340a205b173823,0x27245a15ffd4da2308ff42c407693f5e,
    0xde7503d6b4c2f8b071867b2f44093f08,0x8207da4a44750b6eaaadab132ef70596,0x56c8ae2ff0748c3127d4fb419db93db4,0xcfdc5505748e598e185d85293ae93d03,0x3d259e6ec4170224138847c6b53c028,0x71a4158ff452292086a879a1b394cea3,0xb508c5a84a4ff7612802a4124425118,0x44adf426c8823101750f4c7c10f74093,
    0x2070a800ac225dd7c010eb67690de231,0xc0f0c262a88f146709365528dc68100e,0x85eb82c80aac9abb2f27e05b4fd5a290,0x27f91349f7998e91272f71e80d50e044,0x421fff8f8ee1f4e46d4c3f66f64bb541,0x127da20b020e105656cb7fa52e25b183,0x9a95a3e9d88707089e64da651e0b81c9,0xff99540c38a14fb26d51197453942c1e,
    0xe261139873b46a10d96b348697f58080,0xc2e750045401ed220e916a18b35ad106,0x1ea95d005a9460db514161bd242609e2,0x766ca3c2a634fa325b45b02c78dcede8,0x7cf248cd2497f0429ddc6828e7784904,0xe689d97e134b353ca69c0bc72275374a,0x4c45464685c33aa95adfb3db72fb3894,0x2c54b7dc247bde694298bfa064f1ae87,
    0x3402d39f884004d04ba9741e8a4a8a8b,0xab1dc8ab174c365046993492f3263558,0x127c8abba6ba9820500e3a104a0d8236,0x1b94130a09ad8dedbb0222d8e1191709,0xad0cc5338aa66cb101d4948a227a7aa5,0x7c01ef390a619c3a4c1130d0eb8522ac,0x9210b0c0404079a1105914ccb42f0e8f,0xb2f776d76ff025f4b2ca00a26e1b04b3,
    0x25a7582ed6e5cc81e0d67c620625e514,0xb82e85b737f362b4ae518bb369069c96,0x8bb6b27490a229ccdca12883e1e507ad,0x9948fbfc39030468701f445a1637a047,0x55aa3ff4b87a3f2e66657f71cec8958,0x20d04108f4a4c142f5cc6fdc006cba98,0x5a6353b8805ffcdca106556881b5028c,0xa5cb0857066b42314030ad269a39d018,
    0x449bfdf4681624bddbd8d192feb4205e,0xf3d6e18184ab5596d89ea1583909e884,0x1a654903cae46b0f6f19eacf8c99f0a0,0xdc7753ee43352e2ee187e3e549a3e69c,0x44816650bc0872399fcd3c1f500ba1d,0xb0455b83a329402828d65957d302353,0x2e081700d1ed0b038d5c6a10500f2797,0x36af6a210f839373b98ad6579c5425e,
    0x4eaa833c18417044ba248aaa4be04f56,0x22328c9ed40e9be9322124f537407901,0x7f402870a94dde141132d1b6add5a137,0x600d919acdae591b88bb36556066b5c8,0x8923b427e2cbf423b63b60945163a22e,0xd106d462362d5a3e14f00a25c688b4bf,0x599b0ee3b8b21ce7433d6012962cec87,0x386058c1fb58eca12955fff35e986ec7,
    0xbc12d6164f0332fee75c5c13958c3735,0xc0206b6ab433e9ad69c5b08704c190bb,0xcb044383e88ec8773e213935ce40b767,0xd49a420201d8476854834d5b4100dae6,0x8b565d110fcab14747032a7c846a2242,0x21a1147c066c52cb4f524b374c5a8573,0xe87b898c96852fab71820d01a42d4fa3,0x29e606a26fcf9106086a0e12152998b0,
    0xae10cd142d78e0aa8d0cab1b8ad24c,0x301f6750e63c394a05f405b4f464e896,0xcc46276119c345e786a865067176959d,0xd052036c9ccac3a667a9cab51c71e2e,0xffedd8eceecf34c6010a64e1b0586309,0x9e53623115d82d72b3f46104201ecac7,0x65d2c094ad00960e28317e022e5912b,0x83666699db956f317b70940e17902b62,
    0x902279d88300d62da7330f15e4533f4a,0x786e0bab9861168826e28763f3df0c15,0x4211b8062f68596e5df7287ea90194b8,0x633740f940975f05de75b553a78489c0,0xee8c91f3e8425dd4191c86dcdce65a95,0x599381ca718d427e483ab3ae7fb9c6c6,0x60b832b84b38c3306406002bc879406d,0xd40a00a5ebe3b9bdd4ddf6b5f4edd846,
    0xef131135013c42e192513b34414e07df,0xac9f9d7c12828e2ef444158c781010d2,0x8b8216b48dac90508cc4ad2828b99f08,0xcda901c058add36b5b9f6710a0a48ecd,0x8b0966c8238400cbdb48322a7c00650c,0xc407ad0a2e306ad9140cf647475668d8,0x759f5738f831b6218109605a9cf07cff,0x48013c9398c1f6ed0aecec4c4acf7aa7,
    0x817a4b559ec675c6381a80fb3d1f8b64,0x626185e98197a41733259eba8800c836,0x532991ea07ee7d5185fd7cb6e60e1500,0x5a7ffbb1ebf615a24229e78284f88fd0,0x18e7254a70ec307f68ad9b19caada0af,0x69e0619dfbb8835e03730c2dfa08b43c,0xe008e8436da885bad2f908562d0d4f32,0xa42b03e12c042b5d7d89ed86a97de1aa,
    0x510de959d2036a47ed9d6b6b13ea9c0,0x52c8b53cb12e6336404540e4b86106ca,0x8a3d7f9a728b201ab4c4f8eedf213458,0xfc72460ec8da3bfe4725e7dbb36a843,0x283862096c5bb04a0920e343d7d880d4,0x84bd903124efc1e9fc5b8052b5a51ea8,0x52df90298444267270768700be938d7f,0x54aa5632b58cd6e5a6e0e641491f9230,
    0x42c4541b608642e601184ea3e8beec43,0x8d4f988a8aa0d6f801cf24f6f074c1a9,0xa3d94d1bd32a55028c3f81e65be9d7bc,0x9859910fa24865095bd238babde63514,0x2d6cd8d06c4428b25aa7ba38a122d0a9,0x7885597c05cf2e00984103b704b01bb2,0x5c04a4d0bd661441ca396dd820adbdf0,0x528aa9668c081ccadd30b1f894d3634c,
    0x84d8f1f31146f77f495220acf5af764e,0x63cd65054eeb6cb922044590890f0229,0x9a072d34fb00225918e5b8908a31375,0x96334f88b3cd4012640a7fc454fa2be,0x765a7e194632817c2327b2da88480ac1,0xbd2acd9a4f1f7127859a8a213eb102c4,0x717900e645618024c58c2018e589b015,0x9132a28fc0dabab959820b01d4b8d211,
    0x1db71aed22ee8343ed8d6dca920344d8,0xedc8a49c28205ed65636afdc8072e684,0x31505dc7837ac20c50013087219b738b,0x2a2a318f7f1a2c7fac9c5c916cca9a83,0x1efe2fe08f2855f8674446ad3360573a,0x69da0189a235ae1c79d92f2f302b81,0xc699bccc718875fa805c162ea2d7ae32,0x62e38d8be98b4ce24e8ec402b5829156,
    0x92d37817c0db13abd8360f4aaeac053e,0x166680db48c088cc2e9e718bcfbc4f7b,0x1869e1ca535416baa04c4218070056e0,0xbc0a401dbb19357ca4b82e85696437c0,0x123748eca5013775806c72c50320070,0xd80433e6b]

private def w47Gcd (q : ℕ) : ℕ :=
  Nat.gcd q (Nat.mul PRIM ((w47FactorBins[q % 251]?).getD 1))

private def w47Bit (table : Array ℕ) (modulus q : ℕ) : Bool :=
  let k := q % modulus
  Nat.beq (Nat.mod (Nat.shiftRight ((table[k / 128]?).getD 0) (k % 128)) 2) 1

private def w47Residual (q : ℕ) : Bool :=
  let g := w47Gcd q
  or (and (Nat.blt 1 g) (Nat.blt g q))
    (and (or (Nat.ble q 1) (or (Nat.beq g q)
      (and (w47Bit w47BloomA 32611 q) (w47Bit w47BloomB 32423 q))))
      (isCompSlow q))


/- Each recorded answer is checked with the original proper-factor and Fermat
classifier. The later lookup reuses it only for the identical integer. -/
private def compEntries : Array ℕ := #[
  0x7fffbfdbfff,0xddc7f3ff,0x1ffefffff,0x7fffbdbfffff,0xf37bf7efe,0x79fffeffe,0x1,0xf3dffbfffff,0x2fd0dfeff,0x1750fe02,0x3771fcffe,0xffff7fbfffff,0x5fbfbffff,0x7fffbfdbf,0x4533ff,0x12f7b7ffeff,
  0x1,0xbbbffdef,0x1,0x2fd3fff,0x3fffdefff,0x18ba96e,0x8a67ef,0x987487efff,0x195b9d36ff,0x2fd7bfe,0x1554ffcf,0x1e7bff,0x7fffbfdbfffe,0x5b7f37e,0x5fa1bfe,0x5ddbffffff,
  0x1fbfffffffff,0x79fffef,0xf552846e,0x1,0x2afea7eff,0x79fffef1efff,0x165e5fbf,0x1,0xf3d4913fe,0x1,0x1,0x17c7ffff,0x3ffdf20040b,0x3f127f33b,0x2aa800ffe,0x5ec0eff,
  0x1,0x3f0fcffe,0x1,0x2ffdfffff,0x1777ffbff,0x4b8702,0x1,0x32fa3fe,0x12d20ff,0x4b7bfff,0x1ffefff,0x1,0xf3fffcf,0x555001fbf,0x8fd14403f,0x1,
  0x5fa0ff,0x1,0x7aa94233ffe,0x11fc10fe,0x3cf6f7efe,0x1777ffffbf,0x79efffffcff,0x11772dfef,0x2afff7eff,0x5fa1fffeff,0x2eefff7bf,0x11479f53f,0x1,0x1ffefdfffeff,0x5fbfbff,0x7fffbfdb,
  0xbf43dffbff,0xbf4ffff,0xcffff,0x1,0x1,0x96f7bfff,0x3ffdfbf,0x1fbff00f,0x1e427efff,0x2fd0f3,0x2f715cf,0xcc6003fe,0x17e879be,0x1,0x1,0xf3fffffe,
  0x38e7afff,0x7fffbfff,0x67ffca2bf,0xbff7ffe,0x177ffe,0xbbbffffdfbf,0x55ffd4fff,0x23f821bf,0x1e7b7bf7efff,0x5dfffffffff,0x1,0xc6217ef,0x66fffffff,0x1,0x79fffeffff,0x79effe,
  0x2e920fff,0x3fffdee,0x1977dbf,0x5dfffff,0x5fbfffbff,0xcfffd8fff,0x331801be,0x47f043,0x19b7fefffff,0xe14017e,0x1,0x1f93fd4f,0x2fdffdefff,0xffff7bffff,0x1,0x1,
  0x1,0x3cffff3ff,0x1eabf6ffff,0xfff3ffffff,0x1,0x2aa9fbe,0x1,0x1be5fbffff,0x96f3,0xfff7bffffff,0x1e7fffbe,0x1,0x79edefe,0x5fffffff,0x7efbe83,0x1fbff00ff,
  0x1,0x337feff,0x8073dbe,0x337efffff,0x33fff63,0x67201bffff,0x17e879bffffff,0xc5d66ffff,0x1,0xddc7f3,0x8a67d4e,0x1,0x1,0x1e7ffbfffff,0x1,0x22ee5bfff,
  0x4ae30bf,0x45dcbcffff,0x2fd3fffff,0x5ddbffff,0x1,0x1e7bffffff,0x4bdeffffff,0x1,0x1fbfffffff,0x4b7bdbff,0x2aa9fbffff,0xaaa007bf,0x1,0x12deffffff,0x17e8ffffe,0x4b7bdbfff,
  0xfdffe03f,0x5f7fffffff,0x66307bf,0x79effff3fff,0x157efffffffff,0x203fbefff,0x2efffa1f,0x7fffbdbfff,0x5fa1ef,0x1,0x7ff9ffbfff,0xaaa003fff,0x1,0x1ffef0003f,0x1e7fffffb,0x17b03bfe,
  0x7ffbcffff,0xaaa007bff,0x5ddd10e,0x3fffdfffffbf,0x157f4beff,0x67efffffff,0x67267feff,0x4bdefffe,0x2efffb,0xce4cffe,0x1,0x2eeff,0xffffcffe,0x1fffefffffe,0x3ffdf8003f,0x1,
  0x1,0x198c3ffffff,0x2f715cffff,0x1fbffff,0x12b941efff,0x33183fffe,0x5ddffeffe,0xf37bf7feffe,0x4b8707bfff,0x67ffffeff,0x1,0x17e87fffb,0x3ffdefffff,0x2fd1fb,0xf3dffb,0xffff7fbfff,
  0x147dffd4f,0x7aa94230f,0x7fffbdb,0x3ffdfbfffffff,0x3f0ce10ff,0x22ee5be,0x1,0x4b79f690bf,0x968e83f,0x5f3f7fff,0x1,0x79be,0x6630ff,0x1,0x1,0x2fdfffcffff,
  0x1,0x1,0x12d20f,0x1,0x7fffbfe,0x25ef7ffeffff,0x2efe87f,0x203bfbff,0x96f0ac62f,0x2fd0f3ff,0x7ffbcfff,0x198c3fffff,0x1,0x1ffefcfff,0x7ffbffffff,0x33091ffbfff,
  0x17e8ffffff,0x7ffbfffffff,0x656f46ff,0x79ee,0xcff96ff,0x1,0x17e83fe,0x1,0x12b941ef,0x336ffffffffff,0x1,0x8baa7fbfff,0x2aa9ffbfff,0x5d243ff,0x2fd0fff,0xf3fffffff,
  0x45dfbff,0x4b7fda3,0x23f917bff,0x63115efff,0x96f7bffffff,0xbbfa1fcff,0x336ffffff,0x1,0x19c9bfe,0xbbbffffe,0x5ddffffefe,0x1,0x8cfa1ef,0x38e7affff,0x1554003ffff,0x6ee3ffbff,
  0x25ef6ffffff,0x17e8fffffff,0x1777f443,0x3d54a11bfff,0x25727220f,0x22ea9f53e,0xbbbffe,0x1,0x17b92cfe,0x1c739dff,0x1,0x97ffffbf,0x3cf7ffffbe,0x7fffbffff,0x1,0x1,
  0x5f7ffffffff,0x2aa801ffefe,0x5dfcf87,0xabf25fc2f,0x1,0xf55296f,0x1,0x1,0x1bb8fee,0xbf41feff,0x1,0x25ef7ffef,0x656f46fff,0x7aa94230fff,0x67267ffef,0x1,
  0x1f87e7f52,0x96ecec8fe,0x1f93feffff,0x1,0x18ba93ffff,0xabf7fffefe,0x1,0xb2db83fff,0x45dcbcfff,0x3cf5244ff,0x67ffffff2f,0xbff7ffff,0x1,0x1,0x1,0x3d57effe,
  0x1,0x9b66d3f,0x2cb6e1bff,0x1f93feff,0x1,0x1,0x3cffffff,0x2ffdffe,0x790bff,0x7aa9423ff,0x25bdeffff,0x177ffff,0x1,0x1fbffbe83f,0x3fffdefffe,0x3ffcffffff,
  0x555003ffe,0x1,0x1,0x1,0x4ae4e442,0x1,0x1,0x7fffe7fef,0xf198fff,0x1,0xbf43ce,0x17c7ff,0x18ba96ff,0x1,0x157efdf53,0x1777443,
  0x203fbeffff,0x1,0x8a67eff,0x1,0x3cffff7bfff,0x3f7e0007bff,0x17e83ffe,0x5ddbf,0x1,0x3ffffff,0x1,0x1e6f7efe,0x3fffdffffbf,0x6630fffff,0xc6228f,0x5ec0ecff,
  0x1,0x157f51fb,0x3cfffffff,0x2efffbfff,0x19c9bffff,0xb32fbfe,0x1bb8ffeff,0xc456ff,0x17e87bfffe,0x66fe,0x7fffbdfffbff,0x8fa037eff,0x5ffff7ff,0x1,0x7fffbdbffff,0x1,
  0x1,0x1,0x2fd0ffffffff,0x228f37be,0xbf43ffffff,0x5dffff,0xc622be,0x155400fff,0xbf3ad8d23,0x79effff3ff,0x1,0x790bffe,0x12b941eff,0x968e83,0x5fa1eff,0x4bffffffff,
  0xa3effff,0x1,0x1,0x3d57eff,0x12b93892f,0x1,0x2efffbff,0x12de1d8bf,0x1,0x1,0x177fffffffff,0x1,0xcbe9bf,0x4b8707bf,0x25bdfb482,0xf3dfbfffff,
  0x1,0xbf41ffef,0x1,0x1554fdefe,0xddc4fffe,0x67ffec7bff,0x1554ffcff,0x19fff296e,0x970e03f,0x1e6f7efffff,0x25bdefffff,0xf5528460f,0x2fd0ffffe,0x1,0x7ff9ffbffff,0x337eff,
  0x5fa3ff,0x1,0x1e7bfff,0x1,0x3fffdeffffff,0x71cf7fff,0x1,0x970e03fff,0x4b4741fee,0x1f9287f,0xffff7bf,0x2fd07ffbf,0x1,0x1,0x1eaa515ef,0x1,
  0x3771fdbfff,0x1349dfff,0x45dcb3ff,0x5ddffecffff,0x1,0x3cf6f7efffff,0xabffe9d3f,0x1fffffffbfff,0x7efbd85ef,0x12e31f42fe,0x1f93fffefff,0xbe7efbf,0x67201efff,0x18bacff,0x1,0x66ffffffff,
  0x1,0x1777ffbe,0xbbbffdffbf,0xf3fffe,0x1e427eff,0x8a618e,0x1,0x1,0xffff7fb,0x157effffffff,0x17fefffbffff,0x1,0x11772cffff,0x7fffbe,0xfff38004f,0x337fffeffff,
  0x17e87ffbfe,0x32b73a6ff,0xbbffe7c2fe,0xf54c6ff,0x1ffffbffff,0x5fa1fbff,0x3f7e0007bf,0x79fffeffffe,0x12de61082,0x407d4d43e,0x2fd0ffff,0x1e7fbf,0x2effe87,0x5fbffbfffe,0x1,0xaaa001ffbff,
  0x1,0x4b7bdbfffff,0x7effe82ff,0x25bdecf,0x11772defff,0x3ffcff,0xcdbfe57a3,0x17e8ffe,0xf3d4917bf,0xcfffffff,0x5997cf,0x55ffd4f,0x1,0xfdfffffefff,0x5ddbffffffe,0x79effff,
  0x2e920ffff,0xffffcfffffe,0x7effbe443f,0xf3dfbffffff,0x4b4741fbff,0x5dfffffff,0x1,0xf3fe,0x7ffbcffffe,0x1e7ffb,0x555001fbfff,0xb2db83f,0x174811fb,0x1ffe7000a,0x2aa8007ffbf,0xf3dfbfe,
  0x1e7bfffcf,0x17fffc7e,0x2e9023e,0x1,0x66ffffe,0x1,0x2f9e03efff,0x79fefff,0x79fffef2,0x337fffef,0x2fd0fff7fbe,0x2affffff,0x96ffffff,0xfffffffff,0x5fbffbe,0x1,
  0x1,0x3cffe17be,0x1777ffffb,0x79efdfefe,0x4b7bdbffffff,0xf3dfffefff,0x3cf7eff7eff,0x1,0x5ddbffe,0x63114ff,0x67effffff,0x1fbfff,0xabf7eff,0x25ef7ffefff,0x7aa9457bf,0x5ddd10ff,
  0x177ff3e1f,0x5fa1bffffe,0xdf2ffcf,0x32fa7fbfe,0x165e4fff,0x1554fdefffe,0x1,0x2e921f692f,0x1,0x3cffff78f,0x19c807bf,0x1,0x1777ffb,0x1,0x3f7e0007b,0x5dffffff,
  0x78ca83f,0xf3dfffeff,0x2afea7efff,0x25bdecff,0x4b8c7ff,0x25bdecfff,0x1554007b,0x1,0x65f3a7bff,0x1,0x1,0x555000ffe,0x4b8c7fff,0x1,0x198c780f,0x5fbfffbfff,
  0x7aa636ffe,0x3cffff7bf,0x1ffffbffffff,0x1bae0cc3,0x11772deffff,0x1,0x3fffe,0x67ffec7bfff,0xabfa74e,0xaaa002,0x17fffc7fff,0x12deff,0x25bdecffff,0x2afffffffe,0x3175feff,0x407f7ffff,
  0x1,0x165e5fbff,0x1,0x5ddffecf,0x3ffcffe,0x1,0x1554007bf,0x19c807bfff,0x17fefffbf,0x1,0x1,0xbbb2223,0x1,0x1e7e91ef,0x1,0x1,
  0x67267feffe,0x336fffffff,0x8bb96fffe,0x3ffdfa,0x6ee26ff,0x2e920ff,0x7fffe7feff,0x1,0x4bdefffff,0x17e8ffff,0xf3dfb,0xce4cff,0x98bfef,0x3cffff3,0xf3ffdfbffff,0x1eaa508cfff,
  0x5ffbfbf,0x1,0x1,0x3cffffe,0x1,0x3fffdfeff,0x1,0xffffdeffff,0x2efffbf,0x1,0x79effffffe,0x1,0x97bfed03ff,0x1ffffbfff,0x1,0x19b7feffffff,
  0x1,0x1,0x1,0x1,0x1,0x1,0x8bb96fff,0x3fffdfee,0x1,0xbf43cffff,0x1,0x79efdffef,0x67201bff,0x201cf7bf,0xbf43cffffe,0x1,
  0x1,0xbbbffffff,0x1,0x1,0xcffffffff,0xfff7bffff,0x7ff9f000b,0x63115fa,0x4ae4e443ff,0x31752dbf,0x4b7bffffff,0x1fffeff,0x3ffce0013e,0x1ffef3ff,0x5fa3fffff,0xaaa007ffb,
  0x79bffff,0x5997cfe,0x4bcffff,0x25bdeffffff,0x3fffdedefff,0x2fffffff,0xf5528460ff,0x157effffe,0xbf5ffbff,0x114bdc03,0x101beff,0x1ffefdffefff,0x1,0x2fd07fbf,0xf3dffbffff,0x1,
  0x1,0x1554ffe,0x1,0x1,0x17e879b,0x1,0x1777ffbdfeff,0x18ba96fff,0x1,0x4b8c7ffff,0x4bdefff,0xf3fffdefff,0x97bffffffff,0x2efe8397f,0x555001effe,0x8cfa1eff,
  0x2eefffffffe,0x1,0x1,0x2fd0ffffff,0x1,0x1,0x17e87bf,0x1bb8fedeff,0xe3bfefff,0x11772cf,0x1,0x1,0x197d1fefe,0xbf43fffe,0x17e8fe,0xffff7bfffff,
  0x1,0x1,0x1,0x1,0x1,0x1,0x17e879bffff,0xffffdefff,0x4532a6ff,0xfff7bfff,0x5fa1ffeff,0x1,0x1bb8fedef,0x1,0x79fffffef,0x3ffdfbffe,
  0x96f3483f,0x11772ff,0x11754fff,0x7ff9ffbfffff,0x1ffef3ffff,0x2cb6e0f,0x79effff3,0x2aa801efff,0x1,0x3188afcff,0x5fa1e6f6f,0x1,0x79efffff,0x18c453f,0x5dffcf87,0x1,
  0x55fbf7feff,0x1,0x5dfd0a1f,0x2fd1fbff,0x11fc10ffff,0x3ffdfbfffe,0x1,0x451b48f,0xcad36a64bf,0xcdfbd960b,0x33f7fefff,0x1ffffbe,0x336ff95e8f,0x33f7ffeffff,0x26215bf,0x4bdeffffffff,
  0x1,0x5fa3fff,0x97146ff,0x1,0x177ff,0x1,0x3cf5245efe,0x1,0x1fbfffffe,0x7fffbdbff,0x656befff,0xe3fefee,0x3f7d05effff,0x2f95efe,0x25c63cc8f,0x3cffff3fff,
  0xbbbff,0x1,0x25727222,0x157ff4df3f,0xf3fffffffff,0x1,0x1554fffff,0x7effbe443ff,0x3d57ee,0x1,0x7fffbffffff,0xce4e,0x1,0x1,0x1,0x1,
  0x257283e,0x1e7bfffe,0x1,0x7effc0603,0x3ffcffffffff,0x1ffffbffffffe,0x19b7feff,0x12ffffff,0x1,0x5ffff7ffff,0xbf5ffbe,0x3cfffffffff,0x2efe8397,0xffffdeff,0x2ffdffffff,0x1,
  0x1,0x157ff4df3,0x174811fbfff,0x1,0x1,0x1,0x1,0x1e7fbffff,0x11479bff,0x1,0x98beffe,0x177fffffff,0x5d2047bf,0x3cdefff,0x1777ffbfff,0x1,
  0x12b941effff,0x5ffbfbffe,0x4ae4e83f,0x3fffdefffffff,0x79fffef1ef,0x28fb6fe,0x96ffff,0x5ffbffbff,0x79ffef,0x2fdfffcf,0xabfa953,0x4bdffffefff,0x79ffefcfe,0x96f3fff,0x1,0x331800f,
  0x1,0x3f0fcff,0x1,0x1,0x1,0x1,0xfff7bffffe,0x1,0xbf43cdefff,0x1,0x17e87ffb,0x67ffffef,0x1,0x5f7fffff,0x336fffffffff,0x7fffe7fefffe,
  0x5ddffeffff,0x2fdfffff,0x3fffdfefffe,0x1,0x5fa1ffeffffe,0x672fff,0x1,0x8951d6fff,0x1,0x1,0x1,0x1177effff,0xf3ffe,0x1,0xcfffffe,0x63115fbe,
  0x1eaa508dbff,0x1,0x1,0x1,0x96f3f,0x8bb97bfff,0x1e7fffbc7bf,0x1,0x1e7fbfffff,0x1e7fffbcff,0x1,0x203fbee,0x1,0x5ffbffefff,0x1,0x1,
  0x66123ff,0x1,0x3cdefffff,0x1,0x7ffbcffffff,0x1,0x96f0a0638f,0x1e7fffbcf,0x1,0x1e7ffbff,0x7ff9ffbf,0xaaa003e,0x4b7bffff,0x1f9287ff,0x67201e03,0x157eff,
  0x31752dbff,0x12e1c0fe,0x3fffffff,0x198c3fe,0x555002,0x1,0x1,0x32b74fff,0x1,0x1e7ffbfff,0xbbf72bff,0x5fa1e6f6ff,0x2fd1fbfffff,0x25bced213,0x3771fcff,0x1e7fffbff,
  0x2ea1ff,0x1ffefe,0xce4dfee,0xffff7bff,0xcc6003f,0x8a654e,0x1e7fffa,0x1,0x1,0x7ff9ffbff,0x1,0x1,0x12defff,0x2fd07fbffe,0x1e6f7effe,0x1,
  0x17e87fffbf,0x97ffffbff,0xb2db83ff,0x25bdefff,0x67fff296ff,0x174811fbf,0x7fffbdfffbf,0x4bcfffffff,0x177ffffffff,0x3f7ff41780f,0x96f3fffffff,0x3cf7fffbfff,0x1,0x25bdecfffff,0xf3fffcff,0xf3dbff,
  0x8baa7bf,0x17ffffff,0x1,0x65f3a7bf,0x555000ff,0x79ffefffff,0x2cbc9bf,0x1eaa508cff,0x177ffb97ff,0x1,0x25e7fffeff,0x1,0x1,0x5fa1ffef,0x1ffef3fff,0x33f7feff,
  0x25c62e,0x177f43fbe,0x1,0x65df6fff,0x96fff,0x1,0x1,0x55fff53f,0x17cfdfff,0x1,0x1,0x96f3ffffff,0x1eaa515eff,0x8bb97a,0x8baa7fa,0xf3dffbf,
  0xbbbffdefff,0x1,0x1,0x8c43f40bf,0x2eefffff,0x1,0x1777ffbfffe,0x1,0x1fbff00fff,0x7ffa,0x1ffeffffffff,0x3fffdedef,0xbf7fffff,0xcc61feff,0x25bb3b23f,0x1e7bf,
  0x1,0x1,0x1,0xcfff,0xf3dfbffe,0x157efff,0x3f7e03fff,0x337effff,0x8baa7bfff,0xbd81dbfff,0xf3dffbff,0x337efffffff,0xffffff,0x9b67393ff,0x8baa7fbff,0x2afea54ff,
  0x1,0x2cb3c2ff,0x7aa94230ff,0x23f821bfff,0x1e7bfffcff,0xcadcdf3,0x79bfffff,0x1,0x5fa1fbfffff,0x1554fdef,0xbbbffdefffe,0xf3fffde3e,0x67201eff,0x1,0x1,0x337fefff,
  0x2afffff,0x1,0x45dfbffff,0x11f3c46ff,0x18bacffff,0xcbe8ffff,0x5ddffee,0x3cffff,0x65f3a7fbf,0x45dcb3fff,0x3ffce0013,0xf3ffdfbe,0x1fffffffbf,0xbf43ffe,0x4bcffffe,0x1ffffa,
  0x7fffbdbe,0x6eddf0be,0x2333f7fff,0x177ffffff,0x2afff,0x96f7bf,0xf5528463ff,0x1,0x55fd3a6e,0xf3dbfffff,0x1,0x3cf7fffbff,0x1,0x100efffff,0xf3fffcfffff,0x1,
  0x2efffbfffe,0xf3ffdfa,0x3cf7fffbf,0x1,0x1,0x5ddffecff,0x97bfffffe,0x25bcff,0x12d1d07fbff,0x4b7be,0x2aa802,0x1,0x1,0x2fd1ffbfe,0x12de7690a,0xa3d0311bfe,
  0xbbba21bf,0x1,0x555001fb,0x1,0x555003e,0xfdff7c88ff,0x3fffdedefffe,0x33f7ffef,0x2aa9fbfff,0x1,0xcfffe5fbe,0xf55296ff,0x79fffef3fe,0x7ffbcff,0x2aa9ffbff,0x1,
  0x1554003ffe,0x1,0x1,0x1,0x3f7dfe0a,0x3fffdffffb,0x1554007bff,0xc5d66fe,0x45dcb3,0x97bfff,0x66307bffff,0x1,0x3ffdefff,0x5ddffef7fb,0xcfff96fe,0x2f9e02fff,
  0x66ffff,0x1,0xcfffe5fef,0x3f7ff80fff,0x1,0xc456fff,0x6ee26f,0x19848ffe,0xb3185eff,0x1,0xbf5ffbffff,0xf3fffdeff,0x2eedffefff,0x1,0x1,0x1,
  0x3f7d05efff,0x1fffffffbffff,0x1,0x17ebffffe,0x25ef6f,0x1be5ffbf,0x157effffff,0x1,0x67effe,0x25bfffffff,0x2afff7efff,0x1fbff00ffff,0x26d9b4fff,0x177ffb97,0x2eeffff,0xffffe,
  0x1,0x1fffffffb,0x1,0x1,0x1,0x1,0x2eedffeff,0x1,0x79ffefe,0x1,0x71ce77ff,0x228f3def,0xcbe9bffff,0x4ba3ef,0x7ffbe,0x1,
  0x1,0x2aa800fe,0x1ffefdfffee,0x1,0x337fffeff,0xaaa001ffb,0x5ffffff,0x1,0x2fdfffcff,0x96ffb47bff,0x1fffeffffe,0x1,0x22ee5a,0x1,0x2eefff7bfe,0x4ba3efff,
  0x1,0x2aa803f,0x2effffffa1f,0xbbf72bfff,0x79bff,0x1,0xabfa953f,0x97bb40fe,0x1,0x3c84ffff,0x1ffefffffffff,0xaaa00ffe,0x19b7fcc8f,0xce4ffff,0x1,0x25bdee,
  0xfffffffe,0x25bcfffff,0x79bffffffe,0x2eedccbff,0xfff79ffffbff,0x656f46fffe,0x228f3deff,0xfff3fff,0x1eaa52fff,0x1ffef3f,0x1,0x1,0x555001eff,0xfff7bff,0xbd81cfe,0x33f7ffefff,
  0x25ef6fff,0x157ffffffefff,0xffffdef,0x195b9b38ff,0x28fb6f,0x1,0x1,0x5ffbffefe,0x7ff9ffb,0x1,0xbf7ffffff,0x18ba93ff,0x79ffeffff,0x1,0x1ffefdfffefff,0x1e7ffbffffff,
  0xb2eb5eff,0x33187fbfff,0x96f3ffff,0x1,0x7ffbcf,0x3ffdeff,0x2f6073f,0x3f7d05eff,0x96fffffffff,0xc5d7bff,0x96f3b484f,0xfff7bf,0x18ba93f,0x1,0x7ffbffff]

private def compEntry (i : ℕ) : ℕ := (compEntries[i]?).getD 1
private def compIndex (q : ℕ) : ℕ := (q+q/65536)%1279

private def compEntryCorrect (i : ℕ) : Bool :=
  let n := compEntry i
  decide ((n%2 == 1) = w47Residual (n/2))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem compTableCorrect : (List.range 1279).all compEntryCorrect = true := by
  decide +kernel

private def cachedResidual (q : ℕ) : Bool :=
  let n := compEntry (compIndex q)
  if n/2=q then n%2 == 1 else w47Residual q

private theorem cachedResidual_agrees (q : ℕ) : cachedResidual q = w47Residual q := by
  let i := compIndex q
  let n := compEntry i
  change (if n/2=q then n%2 == 1 else w47Residual q) = w47Residual q
  by_cases h : n/2=q
  · rw [if_pos h]
    have hi : i < 1279 := Nat.mod_lt _ (by decide)
    have checked : compEntryCorrect i = true :=
      List.all_eq_true.mp compTableCorrect i (List.mem_range.mpr hi)
    change decide ((n%2 == 1) = w47Residual (n/2)) = true at checked
    have same : (n%2 == 1) = w47Residual (n/2) := of_decide_eq_true checked
    simpa only [h] using same
  · rw [if_neg h]

private def isComp (q : ℕ) : Bool := or (smallComp q) (cachedResidual q)

private def eFor (z : ℕ) : ℕ :=
  cond (Nat.ble z 127) 7
    (cond (Nat.ble z 8191) 13
      (cond (Nat.ble z 131071) 17
        (cond (Nat.ble z 524287) 19
          (cond (Nat.ble z 2147483647) 31 (cond (Nat.ble z 2305843009213693951) 61 89)))))

private def eDen (z : ℕ) : ℕ :=
  cond (Nat.ble z 127) 378
    (cond (Nat.ble z 8191) 24570
      (cond (Nat.ble z 131071) 393210
        (cond (Nat.ble z 524287) 1572858
          (cond (Nat.ble z 2147483647) 6442450938
            (cond (Nat.ble z 2305843009213693951) 6917529027641081850 1856910058928070412348686330)))))

private def isExcluded (y : ℕ) : Bool :=
  or (Nat.beq y 23) (or (Nat.beq y 137) (Nat.beq y 547))

private def checkChargeLoop (z H M2 s : ℕ) : ℕ → ℕ → Bool
  | 0, v => Nat.blt H (Nat.sub v 1)
  | Nat.succ fuel, v =>
    let q := Nat.sub v 1
    cond (Nat.blt H q) true
      (cond (Nat.blt q z)
        (cond (Nat.blt (Nat.sub (Nat.mul 256 v) 1) z)
          (checkChargeLoop z H M2 s fuel (Nat.mul 256 v))
          (checkChargeLoop z H M2 s fuel (Nat.mul 2 v)))
        (cond (Nat.ble M2 (Nat.mul s (Nat.sub q 1)))
          true
          (and (isComp q) (checkChargeLoop z H M2 s fuel (Nat.mul 2 v)))))

private def checkChargesRec (z H M2 : ℕ) : List ℕ → List ℕ → ℕ → ℕ → Bool
  | [], [], p, s =>
    cond (Nat.blt 1 p) (checkChargeLoop z H M2 s 128 (Nat.mul 2 p)) true
  | f :: xs, cf :: a, p, s =>
    and (checkChargesRec z H M2 xs a p s)
      (let fp := Nat.mul f p
       cond (Nat.blt H (Nat.sub (Nat.mul 2 fp) 1)) true
         (cond (Nat.ble M2 (Nat.mul (Nat.add cf s)
             (Nat.sub (max z (Nat.sub (Nat.mul 2 fp) 1)) 1))) true
           (checkChargesRec z H M2 xs a fp (Nat.add cf s))))
  | _, _, _, _ => false

private def checkCongRec (lo hi : ℕ) : List ℕ → ℕ → Bool
  | [], p =>
    let q := Nat.sub (Nat.mul 6 p) 1
    or (Nat.blt q lo) (or (Nat.blt hi q) (or (not (Nat.beq (Nat.mod q 2097152) 1)) (isComp q)))
  | f :: xs, p =>
    and (checkCongRec lo hi xs p)
      (let fp := Nat.mul f p
       cond (Nat.blt hi (Nat.sub (Nat.mul 6 fp) 1)) true
         (checkCongRec lo hi xs fp))

private def checkCong (b z H : ℕ) (xs : List ℕ) : Bool :=
  let hi := max (Nat.sub z 1) H
  let lo := min (Nat.add b 1) z
  cond (and (Nat.blt hi 2097152) (Nat.blt 1 lo)) true
    (cond (MathFleet.W406.Congruence256.avoids xs) true (checkCongRec lo hi xs 1))

private def listProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => Nat.mul x (listProd xs)

private def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add x (listSum xs)

private def checkFloor (M2 H1 : ℕ) : List ℕ → Bool
  | [] => true
  | cf :: a => and (Nat.ble M2 (Nat.mul cf H1)) (checkFloor M2 H1 a)

private def checkNode (b D : ℕ) (xs : List ℕ) (z H M : ℕ) (a : List ℕ) : Bool :=
  let K2 := Nat.mul 6 (listProd xs)
  let M2 := Nat.mul 2 M
  let H1 := Nat.sub H 1
  let E := eDen z
  let cap := max 2097153 (min H (Nat.sub (Nat.mul 6 z) 1))
  let sx := listSum a
  let A := Nat.sub K2 D
  let lhs := Nat.add
    (Nat.mul (Nat.add (Nat.mul (Nat.mul E M) K2)
      (Nat.add (Nat.mul (Nat.mul (Nat.mul 8 cap) M) K2)
        (Nat.mul (Nat.mul (Nat.mul sx cap) E) K2))) P100)
    (Nat.mul (Nat.mul (Nat.mul cap E) M) K2)
  let rhs := Nat.mul (Nat.mul (Nat.mul (Nat.mul A cap) E) M) P100
  and (Nat.ble 44 z)
  (and (Nat.blt z BOUND128)
  (and (Nat.ble 2 H)
  (and (Nat.blt 0 M)
  (and (Nat.beq xs.length a.length)
  (and (Nat.blt D K2)
  (and (checkFloor M2 H1 a)
  (and (Nat.blt lhs rhs)
  (and (checkCong b z H xs)
    (checkChargesRec z H M2 xs a 1 0)))))))))

private def genChildrenLoop (b z : ℕ) (vs : List ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × List ℕ) → List (ℕ × ℕ × List ℕ)
  | 0, _, _, acc => acc
  | Nat.succ fuel, D2, v, acc =>
    let y := Nat.sub v 1
    cond (Nat.ble z y) acc
      (cond (Nat.ble (Nat.sub (Nat.mul 256 v) 1) b)
        (genChildrenLoop b z vs fuel (Nat.mul 256 D2) (Nat.mul 256 v) acc)
        (let acc' :=
          cond (and (Nat.blt b y) (and (not (isExcluded y)) (not (isComp y))))
            ((y, D2, y :: vs) :: acc)
            acc
         genChildrenLoop b z vs fuel (Nat.mul 2 D2) (Nat.mul 2 v) acc'))

private def genChildrenRec (b D z : ℕ) : List ℕ → ℕ → List ℕ → List (ℕ × ℕ × List ℕ) → List (ℕ × ℕ × List ℕ)
  | [], p, vs, acc =>
    genChildrenLoop b z vs 128 (Nat.mul 2 D) (Nat.mul 2 p) acc
  | f :: xs, p, vs, acc =>
    let acc1 := genChildrenRec b D z xs p (f :: vs) acc
    let fp := Nat.mul f p
    cond (Nat.ble z (Nat.sub (Nat.mul 2 fp) 1)) acc1
      (genChildrenRec b D z xs fp vs acc1)

private def genChildren (b D : ℕ) (xs : List ℕ) (z : ℕ) : List (ℕ × ℕ × List ℕ) :=
  if z ≤ b+1 then [] else genChildrenRec b D z xs 1 [] []

private def activeLower (childLevel b D : ℕ) (xs : List ℕ) : ℕ :=
  if childLevel = 0 then b else max b (D / (6 * xs.prod - D))

private def activeChildren (childLevel b D : ℕ) (xs : List ℕ) (z : ℕ) :=
  genChildren (activeLower childLevel b D xs) D xs z

-- Unverified greedy cost reconstructor (checked by checkNode!)
private def sumMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, m =>
    cond (Nat.beq (Nat.mod m 2) 1)
      (Nat.add x (sumMask xs (Nat.div m 2)))
      (sumMask xs (Nat.div m 2))

private def addAt : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, d, x :: xs => Nat.add x d :: xs
  | Nat.succ i, d, x :: xs => x :: addAt i d xs

private def greedyLoop (z H mask lastIdx : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, a => a
  | Nat.succ fuel, v, a =>
    let q := Nat.sub v 1
    cond (Nat.blt H q) a
      (cond (Nat.blt q z)
        (cond (Nat.blt (Nat.sub (Nat.mul 256 v) 1) z)
          (greedyLoop z H mask lastIdx fuel (Nat.mul 256 v) a)
          (greedyLoop z H mask lastIdx fuel (Nat.mul 2 v) a))
        (let s := sumMask a mask
         let q1 := Nat.sub q 1
         cond (Nat.ble M2GREEDY (Nat.mul s q1)) a
           (cond (isComp q)
             (greedyLoop z H mask lastIdx fuel (Nat.mul 2 v) a)
             (let need := Nat.div (Nat.sub (Nat.add M2GREEDY q1) 1) q1
              addAt lastIdx (Nat.sub need s) a))))

private def greedyRec (z H : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | [], _, _, p, mask, lastIdx, a =>
    cond (Nat.blt 1 p) (greedyLoop z H mask lastIdx 128 (Nat.mul 2 p) a) a
  | f :: xs, idx, bit, p, mask, lastIdx, a =>
    let a1 := greedyRec z H xs (Nat.add idx 1) (Nat.mul 2 bit) p mask lastIdx a
    let fp := Nat.mul f p
    cond (Nat.blt H (Nat.sub (Nat.mul 2 fp) 1)) a1
      (greedyRec z H xs (Nat.add idx 1) (Nat.mul 2 bit) fp (Nat.add mask bit) idx a1)

private def constList (val : ℕ) : List ℕ → List ℕ
  | [] => []
  | _ :: xs => val :: constList val xs

private def greedyA (xs : List ℕ) (z H : ℕ) : List ℕ :=
  let H1 := Nat.sub H 1
  let lo := Nat.div (Nat.sub (Nat.add M2GREEDY H1) 1) H1
  greedyRec z H xs 0 1 1 0 0 (constList lo xs)

inductive Valid : ℕ → ℕ → ℕ → List ℕ → Prop
  | base {l b D xs} : 6 * xs.prod ≤ D → Valid (l + 1) b D xs
  | step {l b D xs z H M a}
      (hok : checkNode b D xs z H M a = true)
      (hch : ∀ s ∈ activeChildren l b D xs z, Valid l s.1 s.2.1 s.2.2) :
      Valid (l + 1) b D xs

abbrev State := ℕ × ℕ × ℕ × List ℕ

-- ==================== BRIDGE LEMMAS ====================

@[local simp] private lemma nadd (a b : ℕ) : Nat.add a b = a + b := rfl
@[local simp] private lemma nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
@[local simp] private lemma nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
@[local simp] private lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
@[local simp] private lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
@[local simp] private lemma npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
@[local simp] private lemma nbeq_t (a b : ℕ) : (Nat.beq a b = true) ↔ a = b := Iff.of_eq Nat.beq_eq
@[local simp] private lemma nbeq_f (a b : ℕ) : (Nat.beq a b = false) ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
@[local simp] private lemma nble_t (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b := Iff.of_eq Nat.ble_eq
@[local simp] private lemma nble_f (a b : ℕ) : (Nat.ble a b = false) ↔ ¬ a ≤ b := by
  rw [← Bool.not_eq_true, Nat.ble_eq]
@[local simp] private lemma nblt_t (a b : ℕ) : (Nat.blt a b = true) ↔ a < b := Iff.of_eq Nat.blt_eq
@[local simp] private lemma nblt_f (a b : ℕ) : (Nat.blt a b = false) ↔ ¬ a < b := by
  rw [← Bool.not_eq_true, Nat.blt_eq]

private lemma listProd_eq (xs : List ℕ) : listProd xs = xs.prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listProd, ih]

private lemma listSum_eq (xs : List ℕ) : listSum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

private lemma checkFloor_sound {M2 H1 : ℕ} {a : List ℕ} (h : checkFloor M2 H1 a = true) :
    ∀ cf ∈ a, M2 ≤ cf * H1 := by
  induction a with
  | nil => intro _ hc; cases hc
  | cons c cs ih =>
    simp only [checkFloor, Bool.and_eq_true, nble_t, nmul] at h
    intro cf hcf
    rcases List.mem_cons.mp hcf with rfl | hcf'
    · exact h.1
    · exact ih h.2 cf hcf'

private lemma prim_eq : PRIM = primList.prod := by decide +kernel

private lemma primList_bounds : ∀ p ∈ primList, 0 < p ∧ p ≤ 499 := by decide

private lemma dvd_list_prod_prime {q : ℕ} (hq : q.Prime) :
    ∀ {L : List ℕ}, q ∣ L.prod → ∃ p ∈ L, q ∣ p
  | [], h => by simp at h; exact absurd h hq.ne_one
  | a :: L, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | hL
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨p, hp, hqp⟩ := dvd_list_prod_prime hq hL
      exact ⟨p, List.mem_cons_of_mem _ hp, hqp⟩

private lemma not_prime_of_gcd_prim {q : ℕ} (hq : 499 < q) (hg : Nat.gcd q PRIM ≠ 1) :
    ¬ q.Prime := by
  intro hp
  have hdvd : Nat.gcd q PRIM ∣ q := Nat.gcd_dvd_left q PRIM
  have heq : Nat.gcd q PRIM = q := ((Nat.dvd_prime hp).mp hdvd).resolve_left hg
  have hqp : q ∣ primList.prod := by
    rw [← prim_eq, ← heq]
    exact Nat.gcd_dvd_right q PRIM
  obtain ⟨p, hpL, hqdiv⟩ := dvd_list_prod_prime hp hqp
  obtain ⟨hppos, hple⟩ := primList_bounds p hpL
  have hqle : q ≤ p := Nat.le_of_dvd hppos hqdiv
  omega

private lemma powMod_eq (m f b e : ℕ) (he : e < 256 ^ f) :
    powMod m f b e = b ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powMod]
  | succ f ih =>
    unfold powMod
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq : Nat.beq e 0 = false := (nbeq_f e 0).mpr he0
      rw [hbeq, cond_false]
      simp only [ndiv, nmod, nmul, npow]
      have hdiv : e / 256 < 256 ^ f := by
        rw [pow_succ'] at he
        exact Nat.div_lt_of_lt_mul he
      rw [ih (e / 256) hdiv]
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
      congr 2
      omega

private lemma pow_mod_prime {q a : ℕ} (hq : q.Prime) (ha : a < q) (ha0 : a ≠ 0) :
    a ^ (q - 1) % q = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : (a : ZMod q) ≠ 0 := by
    intro e
    have he : (a : ZMod q) = (↑(0 : ℕ) : ZMod q) := by simpa using e
    have hmod := (ZMod.natCast_eq_natCast_iff a 0 q).mp he
    change a % q = 0 % q at hmod
    exact ha0 (by simpa [Nat.mod_eq_of_lt ha] using hmod)
  have h := ZMod.pow_card_sub_one_eq_one hn
  have he : ((↑(a ^ (q - 1)) : ZMod q)) = (↑(1 : ℕ) : ZMod q) := by simpa using h
  have hh := (ZMod.natCast_eq_natCast_iff (a ^ (q - 1)) 1 q).mp he
  change a ^ (q - 1) % q = 1 % q at hh
  simpa [Nat.mod_eq_of_lt hq.one_lt] using hh

private lemma bound128_eq : BOUND128 = 256 ^ 16 := by decide +kernel
private lemma bound128_pow2 : BOUND128 = 2 ^ 128 := by decide +kernel
private lemma p100_eq : P100 = 2 ^ 100 := by decide +kernel

private lemma not_prime_of_isCompSlow {q : ℕ} (h : isCompSlow q = true) : ¬ q.Prime := by
  unfold isCompSlow at h
  by_cases h1 : 1 < q
  · rw [(nblt_t 1 q).mpr h1, cond_true] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      nblt_t, nbeq_f, nsub] at h
    rcases h with ⟨h499, hgcd⟩ | ⟨hqb, _, hpow⟩
    · exact not_prime_of_gcd_prim h499 hgcd
    · intro hp
      have hq1 : q - 1 < 256 ^ 16 := by rw [← bound128_eq]; omega
      rcases hpow with ⟨h2, hne⟩ | ⟨h3, hne⟩
      · rw [powMod_eq q 16 2 (q - 1) hq1] at hne
        exact hne (pow_mod_prime hp h2 (by decide))
      · rw [powMod_eq q 16 3 (q - 1) hq1] at hne
        exact hne (pow_mod_prime hp h3 (by decide))
  · intro hp
    exact h1 hp.one_lt

private lemma compositeDivisor {q d : ℕ} (hd : 1 < d) (hlt : d < q)
    (hm : q % d = 0) : ¬ q.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega

private lemma not_prime_of_w47Residual {q : ℕ} (h : w47Residual q = true) : ¬ q.Prime := by
  simp only [w47Residual, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1,hq⟩ | ⟨_,h⟩
  · have h1' : 1 < w47Gcd q := (nblt_t _ _).mp h1
    have hq' : w47Gcd q < q := (nblt_t _ _).mp hq
    intro hprime
    have hd : w47Gcd q ∣ q := Nat.gcd_dvd_left _ _
    rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega
  · exact not_prime_of_isCompSlow h

private lemma not_prime_of_isComp {q : ℕ} (h : isComp q = true) : ¬ q.Prime := by
  simp only [isComp, cachedResidual_agrees, Bool.or_eq_true] at h
  rcases h with hs | hs
  · simp only [smallComp, Bool.and_eq_true, Bool.or_eq_true, nblt_t, nbeq_t, nmod] at hs
    obtain ⟨hq, h | h | h | h | h⟩ := hs
    · exact compositeDivisor (d := 3) (by decide) (by omega) h
    · exact compositeDivisor (d := 5) (by decide) (by omega) h
    · exact compositeDivisor (d := 7) (by decide) (by omega) h
    · exact compositeDivisor (d := 11) (by decide) (by omega) h
    · exact compositeDivisor (d := 13) (by decide) (by omega) h
  · exact not_prime_of_w47Residual hs

private def factor (k : ℕ) : ℕ :=
  if k % 2 == 0 then 3 else if k % 3 == 0 then 7 else if k % 5 == 0 then 31
  else if k % 7 == 0 then 127 else if k % 11 == 0 && 11 < k then 2047
  else if k == 11 then 23 else if k == 23 then 47 else if k == 29 then 233
  else if k == 37 then 223 else if k == 41 then 13367 else if k == 43 then 431
  else if k == 47 then 2351 else if k == 53 then 6361 else if k == 59 then 179951
  else if k == 67 then 193707721 else if k == 71 then 228479 else if k == 73 then 439
  else if k == 79 then 2687 else if k == 83 then 167 else 1

private lemma mersenne_table (k : Fin 89) :
    let q := 2 ^ k.val - 1
    q < 44 ∨ k.val ∈ ([7, 13, 17, 19, 31, 61] : List ℕ) ∨
      (1 < factor k.val ∧ factor k.val < q ∧ factor k.val ∣ q) := by
  revert k
  decide +kernel

private lemma eFor_le_89 (z : ℕ) : eFor z ≤ 89 := by
  unfold eFor
  cases Nat.ble z 127 <;> simp
  cases Nat.ble z 8191 <;> simp
  cases Nat.ble z 131071 <;> simp
  cases Nat.ble z 524287 <;> simp
  cases Nat.ble z 2147483647 <;> simp
  cases Nat.ble z 2305843009213693951 <;> simp

private lemma two_le_eFor (z : ℕ) : 2 ≤ eFor z := by
  unfold eFor
  cases Nat.ble z 127 <;> simp
  cases Nat.ble z 8191 <;> simp
  cases Nat.ble z 131071 <;> simp
  cases Nat.ble z 524287 <;> simp
  cases Nat.ble z 2147483647 <;> simp
  cases Nat.ble z 2305843009213693951 <;> simp

private lemma eDen_eq (z : ℕ) : (eDen z : ℚ) = 3 * ((2 : ℚ) ^ (eFor z) - 2) := by
  unfold eDen eFor
  cases Nat.ble z 127 <;> simp <;> try norm_num
  cases Nat.ble z 8191 <;> simp <;> try norm_num
  cases Nat.ble z 131071 <;> simp <;> try norm_num
  cases Nat.ble z 524287 <;> simp <;> try norm_num
  cases Nat.ble z 2147483647 <;> simp <;> try norm_num
  cases Nat.ble z 2305843009213693951 <;> simp <;> norm_num

private lemma eDen_pos (z : ℕ) : 0 < eDen z := by
  unfold eDen
  cases Nat.ble z 127 <;> simp
  cases Nat.ble z 8191 <;> simp
  cases Nat.ble z 131071 <;> simp
  cases Nat.ble z 524287 <;> simp
  cases Nat.ble z 2147483647 <;> simp
  cases Nat.ble z 2305843009213693951 <;> simp

private lemma eFor_sound {z : ℕ} (hz : 44 ≤ z) (k : Fin (eFor z)) :
    let q := 2 ^ k.val - 1
    q < z ∨ ¬ q.Prime := by
  have h89 := eFor_le_89 z
  have hk := k.isLt
  change 2 ^ k.val - 1 < z ∨ ¬ Nat.Prime (2 ^ k.val - 1)
  rcases mersenne_table ⟨k.val, by omega⟩ with h | h | ⟨ha, hb, hd⟩
  · exact Or.inl (lt_of_lt_of_le h hz)
  · change k.val ∈ ([7, 13, 17, 19, 31, 61] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk ⊢
      have := (nble_f z 127).mp c1; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      have := (nble_f z 8191).mp c2; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      have := (nble_f z 131071).mp c3; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      cases c4 : Nat.ble z 524287 <;> simp [c4] at hk
      have := (nble_f z 524287).mp c4; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      cases c4 : Nat.ble z 524287 <;> simp [c4] at hk
      cases c5 : Nat.ble z 2147483647 <;> simp [c5] at hk
      have := (nble_f z 2147483647).mp c5; omega
    · left; rw [h] at hk ⊢; unfold eFor at hk
      cases c1 : Nat.ble z 127 <;> simp [c1] at hk
      cases c2 : Nat.ble z 8191 <;> simp [c2] at hk
      cases c3 : Nat.ble z 131071 <;> simp [c3] at hk
      cases c4 : Nat.ble z 524287 <;> simp [c4] at hk
      cases c5 : Nat.ble z 2147483647 <;> simp [c5] at hk
      cases c6 : Nat.ble z 2305843009213693951 <;> simp [c6] at hk
      have := (nble_f z 2305843009213693951).mp c6; omega
  · right
    intro hp
    have ht := (Nat.dvd_prime hp).mp hd
    change 1 < factor k.val at ha
    change factor k.val < 2 ^ k.val - 1 at hb
    change factor k.val = 1 ∨ factor k.val = 2 ^ k.val - 1 at ht
    omega

private def lookupNat (xs a : List ℕ) (f : ℕ) : ℕ :=
  ((xs.zip a).lookup f).getD 0

private lemma lookupNat_cons_eq (f cf : ℕ) (xs a : List ℕ) :
    lookupNat (f :: xs) (cf :: a) f = cf := by
  simp [lookupNat]

private lemma lookupNat_cons_ne {f g : ℕ} (hne : g ≠ f) (cf : ℕ) (xs a : List ℕ) :
    lookupNat (f :: xs) (cf :: a) g = lookupNat xs a g := by
  have hb : (g == f) = false := beq_false_of_ne hne
  simp [lookupNat, List.lookup, hb]

private lemma lookupNat_mem {xs a : List ℕ} (hn : xs.Nodup) (hlen : xs.length = a.length)
    {f : ℕ} (hf : f ∈ xs) : lookupNat xs a f ∈ a := by
  induction xs generalizing a with
  | nil => simp at hf
  | cons x xs ih =>
    cases a with
    | nil => simp at hlen
    | cons c cs =>
      rw [List.nodup_cons] at hn
      rcases List.mem_cons.mp hf with rfl | hf'
      · rw [lookupNat_cons_eq]; exact List.mem_cons_self
      · have hne : f ≠ x := fun e => hn.1 (e ▸ hf')
        rw [lookupNat_cons_ne hne]
        exact List.mem_cons_of_mem _ (ih hn.2 (by simpa using hlen) hf')

private lemma sum_lookupNat_eq {xs a : List ℕ} (hn : xs.Nodup) (hlen : xs.length = a.length) :
    (∑ f ∈ xs.toFinset, lookupNat xs a f) = a.sum := by
  induction xs generalizing a with
  | nil =>
    cases a with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a with
    | nil => simp at hlen
    | cons c cs =>
      rw [List.nodup_cons] at hn
      have hxnot : x ∉ xs.toFinset := by simpa using hn.1
      rw [List.toFinset_cons, Finset.sum_insert hxnot, lookupNat_cons_eq, List.sum_cons]
      congr 1
      have hcongr : ∑ f ∈ xs.toFinset, lookupNat (x :: xs) (c :: cs) f =
          ∑ f ∈ xs.toFinset, lookupNat xs cs f := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have hne : f ≠ x := fun e => hxnot (e ▸ hf)
        exact lookupNat_cons_ne hne c xs cs
      rw [hcongr]
      exact ih hn.2 (by simpa using hlen)

private lemma checkChargeLoop_sound {z H M2 s : ℕ} :
    ∀ {fuel v : ℕ}, 2 ≤ v → checkChargeLoop z H M2 s fuel v = true →
      ∀ j : ℕ, let q := 2 ^ j * v - 1
        z ≤ q → q ≤ H → q.Prime → M2 ≤ s * (q - 1)
  | 0, v, hv, hok, j => by
    intro q _ hqH _
    simp only [checkChargeLoop, nblt_t, nsub] at hok
    have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
    dsimp only [q] at hqH
    omega
  | Nat.succ fuel, v, hv, hok, j => by
    unfold checkChargeLoop at hok
    simp only [nsub, nmul] at hok
    by_cases hH : H < v - 1
    · intro q _ hqH _
      have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
      dsimp only [q] at hqH
      omega
    · rw [(nblt_f H (v - 1)).mpr hH, cond_false] at hok
      by_cases hz : v - 1 < z
      · rw [(nblt_t (v - 1) z).mpr hz, cond_true] at hok
        by_cases h256 : 256 * v - 1 < z
        · rw [(nblt_t (256 * v - 1) z).mpr h256, cond_true] at hok
          intro q hqz hqH hqp
          by_cases hj8 : j < 8
          · have hp8 : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
            have hle : 2 ^ j * v ≤ 128 * v := by
              have : 2 ^ 7 = 128 := by decide
              rw [this] at hp8
              exact Nat.mul_le_mul_right v hp8
            dsimp only [q] at hqz
            omega
          · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 8 := ⟨j - 8, by omega⟩
            have ih := checkChargeLoop_sound (fuel := fuel) (v := 256 * v) (by omega) hok j'
            have heq : 2 ^ (j' + 8) * v = 2 ^ j' * (256 * v) := by ring
            simp only [q, heq] at hqz hqH hqp ⊢
            exact ih hqz hqH hqp
        · rw [(nblt_f (256 * v - 1) z).mpr h256, cond_false] at hok
          cases j with
          | zero =>
            intro q hqz _ _
            simp only [q, pow_zero, one_mul] at hqz
            omega
          | succ j' =>
            have ih := checkChargeLoop_sound (fuel := fuel) (v := 2 * v) (by omega) hok j'
            intro q hqz hqH hqp
            have heq : 2 ^ (j' + 1) * v = 2 ^ j' * (2 * v) := by ring
            simp only [q, heq] at hqz hqH hqp ⊢
            exact ih hqz hqH hqp
      · rw [(nblt_f (v - 1) z).mpr hz, cond_false] at hok
        by_cases hcut : M2 ≤ s * (v - 1 - 1)
        · intro q _ _ _
          have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
          have hsub : v - 1 - 1 ≤ q - 1 := by dsimp only [q]; omega
          exact hcut.trans (Nat.mul_le_mul_left s hsub)
        · rw [(nble_f M2 _).mpr hcut, cond_false, Bool.and_eq_true] at hok
          cases j with
          | zero =>
            intro q _ _ hqp
            simp only [q, pow_zero, one_mul] at hqp
            exact absurd hqp (not_prime_of_isComp hok.1)
          | succ j' =>
            have ih := checkChargeLoop_sound (fuel := fuel) (v := 2 * v) (by omega) hok.2 j'
            intro q hqz hqH hqp
            have heq : 2 ^ (j' + 1) * v = 2 ^ j' * (2 * v) := by ring
            simp only [q, heq] at hqz hqH hqp ⊢
            exact ih hqz hqH hqp

private lemma checkChargesRec_sound {z H M2 : ℕ} :
    ∀ {xs a : List ℕ} {p s : ℕ},
      xs.Nodup → xs.length = a.length → (∀ x ∈ xs, 1 < x) → 1 ≤ p →
      checkChargesRec z H M2 xs a p s = true →
      ∀ {U : Finset ℕ}, U ⊆ xs.toFinset →
        let P := p * (∏ f ∈ U, f)
        let S := s + (∑ f ∈ U, lookupNat xs a f)
        1 < P →
        ∀ j : ℕ, let q := 2 ^ j * (2 * P) - 1
          z ≤ q → q ≤ H → q.Prime → M2 ≤ S * (q - 1)
  | [], [], p, s, _, _, _, hp, hok, U, hU => by
    have hUe : U = ∅ := Finset.subset_empty.mp hU
    subst hUe
    intro P S hP1 j q hqz hqH hqp
    have hP0 : P = p := by simp [P]
    have hS0 : S = s := by simp [S]
    have hq0 : q = 2 ^ j * (2 * p) - 1 := by simp [q, hP0]
    rw [hP0] at hP1
    rw [hq0] at hqz hqH hqp ⊢
    rw [hS0]
    unfold checkChargesRec at hok
    simp only [nmul] at hok
    rw [(nblt_t 1 p).mpr hP1, cond_true] at hok
    exact checkChargeLoop_sound (by omega) hok j hqz hqH hqp
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | f :: xs, cf :: a, p, s, hn, hlen, hgt, hp, hok, U, hU => by
    rw [List.nodup_cons] at hn
    have hgt_f : 1 < f := hgt f List.mem_cons_self
    have hgt_xs : ∀ x ∈ xs, 1 < x := fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    have hlen' : xs.length = a.length := by simpa using hlen
    unfold checkChargesRec at hok
    simp only [Bool.and_eq_true, nmul, nsub, nadd] at hok
    have hsub : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      simpa [hx'.1] using hU hx'.2
    have hsum_congr : ∑ g ∈ U.erase f, lookupNat (f :: xs) (cf :: a) g =
        ∑ g ∈ U.erase f, lookupNat xs a g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      exact lookupNat_cons_ne (Finset.mem_erase.mp hg).1 cf xs a
    by_cases hf : f ∈ U
    · intro P S hP1 j q hqz hqH hqp
      have hPeq : P = (f * p) * ∏ g ∈ U.erase f, g := by
        dsimp only [P]
        conv_lhs => rw [← Finset.insert_erase hf, Finset.prod_insert (by simp)]
        ring
      have hSeq : S = (cf + s) + ∑ g ∈ U.erase f, lookupNat xs a g := by
        dsimp only [S]
        conv_lhs => rw [← Finset.insert_erase hf, Finset.sum_insert (by simp), lookupNat_cons_eq, hsum_congr]
        ring
      have hprod_ge : 1 ≤ ∏ g ∈ U.erase f, g :=
        Finset.one_le_prod' fun g hg => by
          have := hgt_xs g (List.mem_toFinset.mp (hsub hg))
          omega
      by_cases hprune : H < 2 * (f * p) - 1
      · have hle1 : f * p ≤ P := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
        have hle2 : 2 * P ≤ 2 ^ j * (2 * P) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
        dsimp only [q] at hqH
        omega
      · have hok2 := hok.2
        rw [(nblt_f H (2 * (f * p) - 1)).mpr hprune, cond_false] at hok2
        by_cases hpaid : M2 ≤ (cf+s) * (max z (2*(f*p)-1)-1)
        · have hp_le : f*p ≤ P := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
          have hpow : 2*P ≤ 2^j*(2*P) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
          have hqlo : max z (2*(f*p)-1) ≤ q := by
            apply max_le hqz
            dsimp only [q]
            omega
          have hcost : cf+s ≤ S := by rw [hSeq]; omega
          exact hpaid.trans (Nat.mul_le_mul hcost (Nat.sub_le_sub_right hqlo 1))
        · rw [(nble_f M2 ((cf+s)*(max z (2*(f*p)-1)-1))).mpr hpaid, cond_false] at hok2
          have hfp_ge : 1 ≤ f * p := by nlinarith
          have hP1' : 1 < (f * p) * ∏ g ∈ U.erase f, g := hPeq ▸ hP1
          have hres := checkChargesRec_sound hn.2 hlen' hgt_xs hfp_ge hok2 hsub hP1' j
          simp only [← hPeq, ← hSeq] at hres
          exact hres hqz hqH hqp
    · have he : U.erase f = U := Finset.erase_eq_of_notMem hf
      rw [he] at hsub hsum_congr
      intro P S hP1 j q hqz hqH hqp
      have hSeq : S = s + ∑ g ∈ U, lookupNat xs a g := by dsimp only [S]; rw [hsum_congr]
      have hres := checkChargesRec_sound hn.2 hlen' hgt_xs hp hok.1 hsub hP1 j
      rw [← hSeq] at hres
      exact hres hqz hqH hqp

private lemma checkCongRec_sound {lo hi : ℕ} :
    ∀ {xs : List ℕ} {p : ℕ},
      (∀ x ∈ xs, 1 < x) → 1 ≤ p →
      checkCongRec lo hi xs p = true →
      ∀ {U : Finset ℕ}, U ⊆ xs.toFinset →
        let q := 6 * (p * (∏ f ∈ U, f)) - 1
        lo ≤ q → q ≤ hi → q % 2097152 = 1 → ¬ q.Prime
  | [], p, _, _, hok, U, hU => by
    have hUe : U = ∅ := Finset.subset_empty.mp hU
    subst hUe
    intro q hlo hhi hmod hqp
    dsimp only [q] at hlo hhi hmod hqp
    simp only [Finset.prod_empty, mul_one] at hlo hhi hmod hqp
    unfold checkCongRec at hok
    simp only [Bool.or_eq_true, nblt_t, Bool.not_eq_true', nbeq_f, nsub, nmul, nmod] at hok
    rcases hok with h1 | h2 | h3 | h4
    · omega
    · omega
    · exact h3 hmod
    · exact not_prime_of_isComp h4 hqp
  | f :: xs, p, hgt, hp, hok, U, hU => by
    have hgt_f : 1 < f := hgt f List.mem_cons_self
    have hgt_xs : ∀ x ∈ xs, 1 < x := fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    unfold checkCongRec at hok
    simp only [Bool.and_eq_true, nmul, nsub] at hok
    have hsub : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      simpa [hx'.1] using hU hx'.2
    by_cases hf : f ∈ U
    · intro q hlo hhi hmod hqp
      have hPeq : p * (∏ g ∈ U, g) = (f * p) * (∏ g ∈ U.erase f, g) := by
        conv_lhs => rw [← Finset.insert_erase hf, Finset.prod_insert (by simp)]
        ring
      have hprod_ge : 1 ≤ ∏ g ∈ U.erase f, g :=
        Finset.one_le_prod' fun g hg => by
          have := hgt_xs g (List.mem_toFinset.mp (hsub hg))
          omega
      by_cases hprune : hi < 6 * (f * p) - 1
      · have hle : f * p ≤ p * (∏ g ∈ U, g) := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
        dsimp only [q] at hhi
        omega
      · have hok2 := hok.2
        rw [(nblt_f hi (6 * (f * p) - 1)).mpr hprune, cond_false] at hok2
        have hfp_ge : 1 ≤ f * p := by nlinarith
        have hres := checkCongRec_sound hgt_xs hfp_ge hok2 hsub
        rw [← hPeq] at hres
        exact hres hlo hhi hmod hqp
    · have he : U.erase f = U := Finset.erase_eq_of_notMem hf
      rw [he] at hsub
      exact checkCongRec_sound hgt_xs hp hok.1 hsub

private lemma mem_genChildrenLoop_of_mem {b z : ℕ} {vs : List ℕ} :
    ∀ {fuel D2 v : ℕ} {acc : List (ℕ × ℕ × List ℕ)} {x},
      x ∈ acc → x ∈ genChildrenLoop b z vs fuel D2 v acc
  | 0, _, _, _, _, hx => hx
  | Nat.succ fuel, D2, v, acc, x, hx => by
    unfold genChildrenLoop
    simp only [nsub, nmul]
    by_cases hzy : z ≤ v - 1
    · rw [(nble_t z (v - 1)).mpr hzy, cond_true]; exact hx
    · rw [(nble_f z (v - 1)).mpr hzy, cond_false]
      by_cases h256 : 256 * v - 1 ≤ b
      · rw [(nble_t (256 * v - 1) b).mpr h256, cond_true]
        exact mem_genChildrenLoop_of_mem hx
      · rw [(nble_f (256 * v - 1) b).mpr h256, cond_false]
        apply mem_genChildrenLoop_of_mem
        cases (Nat.blt b (v - 1) && (!isExcluded (v - 1) && !isComp (v - 1)))
        · simpa using hx
        · simpa using List.mem_cons_of_mem _ hx

private lemma genChildrenLoop_complete {b z : ℕ} {vs : List ℕ} :
    ∀ {fuel D2 v : ℕ} {acc : List (ℕ × ℕ × List ℕ)} {j : ℕ},
      j < fuel →
      let y := 2 ^ j * v - 1
      b < y → y < z → y.Prime → y ∉ ({23, 137, 547} : Finset ℕ) →
      (y, 2 ^ j * D2, y :: vs) ∈ genChildrenLoop b z vs fuel D2 v acc
  | 0, _, _, _, _, hj => by omega
  | Nat.succ fuel, D2, v, acc, j, hj => by
    intro y hby hyz hyp hyex
    have hnotz : ¬ z ≤ v - 1 := by
      have hle : v ≤ 2 ^ j * v := Nat.le_mul_of_pos_left v Nat.one_le_two_pow
      dsimp only [y] at hyz
      omega
    unfold genChildrenLoop
    simp only [nsub, nmul]
    rw [(nble_f z (v - 1)).mpr hnotz, cond_false]
    by_cases h256 : 256 * v - 1 ≤ b
    · rw [(nble_t (256 * v - 1) b).mpr h256, cond_true]
      by_cases hj8 : j < 8
      · have hp8 : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        have hle : 2 ^ j * v ≤ 128 * v := by
          have : 2 ^ 7 = 128 := by decide
          rw [this] at hp8
          exact Nat.mul_le_mul_right v hp8
        dsimp only [y] at hby
        omega
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 8 := ⟨j - 8, by omega⟩
        have heq1 : 2 ^ (j' + 8) * v = 2 ^ j' * (256 * v) := by ring
        have heq2 : 2 ^ (j' + 8) * D2 = 2 ^ j' * (256 * D2) := by ring
        rw [heq2]
        have hy' : y = 2 ^ j' * (256 * v) - 1 := by simp [y, heq1]
        rw [hy'] at hby hyz hyp hyex ⊢
        exact genChildrenLoop_complete (fuel := fuel) (by omega) hby hyz hyp hyex
    · rw [(nble_f (256 * v - 1) b).mpr h256, cond_false]
      cases j with
      | zero =>
        have hy_eq : y = v - 1 := by simp [y]
        have hcond1 : Nat.blt b (v - 1) = true := (nblt_t b (v - 1)).mpr (hy_eq ▸ hby)
        have hcond2 : isExcluded (v - 1) = false := by
          rw [← hy_eq]
          have hne : y ≠ 23 ∧ y ≠ 137 ∧ y ≠ 547 := by
            simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hyex
          unfold isExcluded
          simp [hne.1, hne.2.1, hne.2.2]
        have hcond3 : isComp (v - 1) = false := by
          cases hc : isComp (v - 1) with
          | false => rfl
          | true => exact absurd (hy_eq ▸ hyp) (not_prime_of_isComp hc)
        apply mem_genChildrenLoop_of_mem
        rw [hcond1, hcond2, hcond3]
        simp only [Bool.not_false, Bool.and_self, cond_true, pow_zero, one_mul, ← hy_eq]
        exact List.mem_cons_self
      | succ j' =>
        have heq1 : 2 ^ (j' + 1) * v = 2 ^ j' * (2 * v) := by ring
        have heq2 : 2 ^ (j' + 1) * D2 = 2 ^ j' * (2 * D2) := by ring
        rw [heq2]
        have hy' : y = 2 ^ j' * (2 * v) - 1 := by simp [y, heq1]
        rw [hy'] at hby hyz hyp hyex ⊢
        exact genChildrenLoop_complete (fuel := fuel) (Nat.lt_of_succ_lt_succ hj) hby hyz hyp hyex

private lemma mem_genChildrenRec_of_mem {b D z : ℕ} :
    ∀ {xs : List ℕ} {p : ℕ} {vs : List ℕ} {acc : List (ℕ × ℕ × List ℕ)} {x},
      x ∈ acc → x ∈ genChildrenRec b D z xs p vs acc
  | [], _, _, _, _, hx => mem_genChildrenLoop_of_mem hx
  | f :: xs, p, vs, acc, x, hx => by
    unfold genChildrenRec
    simp only [nmul, nsub]
    have h1 := mem_genChildrenRec_of_mem (b := b) (D := D) (z := z) (xs := xs) (p := p) (vs := f :: vs) hx
    by_cases hpr : z ≤ 2 * (f * p) - 1
    · rw [(nble_t z (2 * (f * p) - 1)).mpr hpr, cond_true]; exact h1
    · rw [(nble_f z (2 * (f * p) - 1)).mpr hpr, cond_false]
      exact mem_genChildrenRec_of_mem (b := b) (D := D) (z := z) h1

private lemma genChildrenRec_complete {b D z : ℕ} (hz : z < BOUND128) :
    ∀ {xs : List ℕ} {p : ℕ} {vs : List ℕ} {acc : List (ℕ × ℕ × List ℕ)},
      xs.Nodup → vs.Nodup → (∀ x ∈ xs, x ∉ vs) → (∀ x ∈ xs, 1 < x) → 1 ≤ p →
      ∀ {U : Finset ℕ}, U ⊆ xs.toFinset →
        ∀ {k : ℕ}, 1 ≤ k →
          let y := 2 ^ k * (p * (∏ f ∈ U, f)) - 1
          b < y → y < z → y.Prime → y ∉ ({23, 137, 547} : Finset ℕ) →
          ∃ vs', (y, D * 2 ^ k, y :: vs') ∈ genChildrenRec b D z xs p vs acc ∧
            vs'.toFinset = vs.toFinset ∪ (xs.toFinset \ U) ∧ vs'.Nodup
  | [], p, vs, acc, _, hnv, _, _, hp, U, hU, k, hk => by
    have hUe : U = ∅ := Finset.subset_empty.mp hU
    subst hUe
    intro y hby hyz hyp hyex
    have hy0 : y = 2 ^ k * p - 1 := by simp [y]
    rw [hy0] at hby hyz hyp hyex ⊢
    refine ⟨vs, ?_, by simp, hnv⟩
    unfold genChildrenRec
    simp only [nmul]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj128 : j < 128 := by
      by_contra hge
      have h128 : 128 ≤ j := by omega
      have hpow : 2 ^ 128 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h128
      have hbig : 2 ^ 128 ≤ 2 ^ (j + 1) * p - 1 := by
        have h1 : 2 ^ (j + 1) * p = 2 * (2 ^ j * p) := by ring
        rw [h1]
        have h2 : 2 ^ 128 ≤ 2 ^ j * p := hpow.trans (Nat.le_mul_of_pos_right _ hp)
        omega
      change 2 ^ (j + 1) * p - 1 < z at hyz
      rw [bound128_pow2] at hz
      omega
    have heq1 : 2 ^ (j + 1) * p = 2 ^ j * (2 * p) := by ring
    have heq2 : D * 2 ^ (j + 1) = 2 ^ j * (2 * D) := by ring
    rw [heq2, heq1]
    rw [heq1] at hby hyz hyp hyex
    exact genChildrenLoop_complete hj128 hby hyz hyp hyex
  | f :: xs, p, vs, acc, hnx, hnv, hdisj, hgt, hp, U, hU, k, hk => by
    rw [List.nodup_cons] at hnx
    have hgt_f : 1 < f := hgt f List.mem_cons_self
    have hgt_xs : ∀ x ∈ xs, 1 < x := fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    have hf_not_vs : f ∉ vs := hdisj f List.mem_cons_self
    have hdisj_xs : ∀ x ∈ xs, x ∉ vs := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    have hsub : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      simpa [hx'.1] using hU hx'.2
    intro y hby hyz hyp hyex
    unfold genChildrenRec
    simp only [nmul, nsub]
    by_cases hf : f ∈ U
    · have hPeq : p * (∏ g ∈ U, g) = (f * p) * (∏ g ∈ U.erase f, g) := by
        conv_lhs => rw [← Finset.insert_erase hf, Finset.prod_insert (by simp)]
        ring
      have hprod_ge : 1 ≤ ∏ g ∈ U.erase f, g :=
        Finset.one_le_prod' fun g hg => by
          have := hgt_xs g (List.mem_toFinset.mp (hsub hg))
          omega
      have hnotpr : ¬ z ≤ 2 * (f * p) - 1 := by
        have hle1 : f * p ≤ p * (∏ g ∈ U, g) := by rw [hPeq]; exact Nat.le_mul_of_pos_right _ hprod_ge
        have hle2 : 2 ≤ 2 ^ k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          rw [pow_succ]; omega
        have hle3 : 2 * (f * p) ≤ 2 ^ k * (p * (∏ g ∈ U, g)) := Nat.mul_le_mul hle2 hle1
        dsimp only [y] at hyz
        omega
      rw [(nble_f z (2 * (f * p) - 1)).mpr hnotpr, cond_false]
      have hfp_ge : 1 ≤ f * p := by nlinarith
      have hy' : y = 2 ^ k * ((f * p) * (∏ g ∈ U.erase f, g)) - 1 := by simp [y, hPeq]
      rw [hy'] at hby hyz hyp hyex ⊢
      obtain ⟨vs', hmem, hset, hnodup⟩ :=
        genChildrenRec_complete hz hnx.2 hnv hdisj_xs hgt_xs hfp_ge hsub hk hby hyz hyp hyex
      refine ⟨vs', hmem, ?_, hnodup⟩
      rw [hset]
      ext x
      by_cases e : x = f
      · subst x; simp [hf, hf_not_vs, hnx.1]
      · simp [e]
    · have he : U.erase f = U := Finset.erase_eq_of_notMem hf
      rw [he] at hsub
      have hnv' : (f :: vs).Nodup := List.nodup_cons.mpr ⟨hf_not_vs, hnv⟩
      have hdisj' : ∀ x ∈ xs, x ∉ f :: vs := by
        intro x hx hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hnx.1 hx
        · exact hdisj_xs x hx hmem'
      obtain ⟨vs', hmem, hset, hnodup⟩ :=
        genChildrenRec_complete hz hnx.2 hnv' hdisj' hgt_xs hp hsub hk hby hyz hyp hyex
      refine ⟨vs', ?_, ?_, hnodup⟩
      · by_cases hpr : z ≤ 2 * (f * p) - 1
        · rw [(nble_t z (2 * (f * p) - 1)).mpr hpr, cond_true]; exact hmem
        · rw [(nble_f z (2 * (f * p) - 1)).mpr hpr, cond_false]
          exact mem_genChildrenRec_of_mem hmem
      · rw [hset]
        ext x
        by_cases e : x = f
        · subst x; simp [hf]
        · simp [e]

private lemma budget_rat_of_nat {K D z H M sx : ℕ}
    (hK : 0 < K) (hD : D < 2 * K) (hM : 0 < M)
    (hlt :
      ((eDen z * M * (2 * K) + (8 * max 2097153 (min H (6 * z - 1)) * M * (2 * K) +
        sx * max 2097153 (min H (6 * z - 1)) * eDen z * (2 * K))) * P100 +
        max 2097153 (min H (6 * z - 1)) * eDen z * M * (2 * K)) <
      (2 * K - D) * max 2097153 (min H (6 * z - 1)) * eDen z * M * P100) :
    (1 : ℚ) / (max 2097153 (min H (6 * z - 1)) : ℕ) +
      8 / (3 * ((2 : ℚ) ^ (eFor z) - 2)) + ((sx : ℚ) / (M : ℚ)) <
      1 - ((D : ℚ) / (K : ℚ)) / 2 - 1 / (2 : ℚ) ^ 100 := by
  set cap : ℕ := max 2097153 (min H (6 * z - 1))
  set E : ℕ := eDen z
  have hcap_pos : (0 : ℚ) < (cap : ℚ) := by
    have : 0 < cap := lt_of_lt_of_le (by decide : 0 < 2097153) (le_max_left _ _)
    exact_mod_cast this
  have hE_pos : (0 : ℚ) < (E : ℚ) := by exact_mod_cast eDen_pos z
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  have hP_pos : (0 : ℚ) < (P100 : ℚ) := by
    have : 0 < P100 := by decide
    exact_mod_cast this
  rw [← eDen_eq z]
  have hP100 : (P100 : ℚ) = (2 : ℚ) ^ 100 := by
    rw [p100_eq]; push_cast; rfl
  rw [← hP100]
  have hltQ :
      (((E * M * (2 * K) + (8 * cap * M * (2 * K) + sx * cap * E * (2 * K))) * P100 +
        cap * E * M * (2 * K) : ℕ) : ℚ) <
      (((2 * K - D) * cap * E * M * P100 : ℕ) : ℚ) := by
    exact_mod_cast hlt
  have hsubQ : ((2 * K - D : ℕ) : ℚ) = 2 * (K : ℚ) - (D : ℚ) := by
    rw [Nat.cast_sub (le_of_lt hD)]; push_cast; rfl
  push_cast at hltQ
  rw [hsubQ] at hltQ
  have hden : (0 : ℚ) < (cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) * (P100 : ℚ) := by
    positivity
  have hdiff :
      (1 - ((D : ℚ) / (K : ℚ)) / 2 - 1 / (P100 : ℚ)) -
        ((1 : ℚ) / (cap : ℚ) + 8 / (E : ℚ) + (sx : ℚ) / (M : ℚ)) =
      (((2 * (K : ℚ) - (D : ℚ)) * (cap : ℚ) * (E : ℚ) * (M : ℚ) * (P100 : ℚ)) -
        (((E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
          (8 * (cap : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
            (sx : ℚ) * (cap : ℚ) * (E : ℚ) * (2 * (K : ℚ)))) * (P100 : ℚ) +
          (cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ)))) /
      ((cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) * (P100 : ℚ)) := by
    field_simp [hcap_pos.ne', hE_pos.ne', hM_pos.ne', hK_pos.ne', hP_pos.ne']
    ring
  have hnum : (0 : ℚ) <
      ((2 * (K : ℚ) - (D : ℚ)) * (cap : ℚ) * (E : ℚ) * (M : ℚ) * (P100 : ℚ)) -
        (((E : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
          (8 * (cap : ℚ) * (M : ℚ) * (2 * (K : ℚ)) +
            (sx : ℚ) * (cap : ℚ) * (E : ℚ) * (2 * (K : ℚ)))) * (P100 : ℚ) +
          (cap : ℚ) * (E : ℚ) * (M : ℚ) * (2 * (K : ℚ))) := by linarith
  have hpos : (0 : ℚ) <
      (1 - ((D : ℚ) / (K : ℚ)) / 2 - 1 / (P100 : ℚ)) -
        ((1 : ℚ) / (cap : ℚ) + 8 / (E : ℚ) + (sx : ℚ) / (M : ℚ)) := by
    rw [hdiff]
    exact div_pos hnum hden
  linarith

private theorem successorTerminalIff {c D k j p : ℕ} {X U : Finset ℕ}
    (hj : j ≤ c) (sub : U ⊆ X) (fresh : p ∉ X \ U)
    (factor : 2^k * 3^j * (∏ f∈U, f) = p+1) :
    2 * (3^(c-j+1) * (∏ f∈insert p (X \ U), f)) ≤ D*2^k ↔
    (2 * (3^(c+1) * (∏ f∈X, f))) * p ≤ D*(p+1) := by
  let A := 3^j * (∏ f∈U, f)
  let B := 2 * (3^(c+1) * (∏ f∈X, f))
  let C := 2 * (3^(c-j+1) * (∏ f∈insert p (X \ U), f))
  have factor' : 2^k * A = p+1 := by
    simpa only [A, Nat.mul_assoc] using factor
  have pos : 0 < A := by
    by_contra! hz
    have zero : A = 0 := by omega
    rw [zero, Nat.mul_zero] at factor'
    omega
  have split₁ : 3^(c-j+1) * 3^j = (3:ℕ)^(c+1) := by
    rw [← pow_add]
    congr 1
    omega
  have split₂ : (∏ f∈X \ U, f) * (∏ f∈U, f) = ∏ f∈X, f :=
    Finset.prod_sdiff (f := fun f : ℕ => f) sub
  have child : C*A = B*p := by
    dsimp [A,B,C]
    rw [Finset.prod_insert fresh]
    calc
      _ = 2*p*(3^(c-j+1)*3^j)*((∏ f∈X \ U, f)*(∏ f∈U, f)) := by ring
      _ = _ := by rw [split₁,split₂]; ring
  have parent : (D*2^k)*A = D*(p+1) := by
    rw [Nat.mul_assoc, factor']
  change C ≤ D*2^k ↔ B*p ≤ D*(p+1)
  constructor
  · intro h
    have bound := Nat.mul_le_mul_right A h
    rwa [child,parent] at bound
  · intro h
    by_contra! smaller
    have bad := Nat.mul_lt_mul_of_pos_right smaller pos
    rw [parent,child] at bad
    omega

private theorem terminalThreshold {B D p : ℕ} (hD : D ≤ B) :
    B*p ≤ D*(p+1) ↔ (B-D)*p ≤ D := by
  have split : B*p = (B-D)*p+D*p := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [split, Nat.mul_add, Nat.mul_one]
  omega

private abbrev W (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  c = 0 ∧ ∃ xs : List ℕ, xs.Nodup ∧ xs.toFinset = X ∧
    (∀ x ∈ xs, 1 < x ∧ x ≤ b) ∧ Valid l b D xs

theorem derive_of_valid {l b D : ℕ} {xs : List ℕ} (hn : xs.Nodup)
    (hb : ∀ x ∈ xs, 1 < x ∧ x ≤ b) (hroot : Valid l b D xs) :
    MathFleet.W114.Derives l b 0 D xs.toFinset := by
  apply MathFleet.W114.hasWitness_derives
  refine ⟨W, ⟨rfl, xs, hn, rfl, hb, hroot⟩, ?_, ?_⟩
  · rintro b c D X ⟨_, xs, _, _, _, hv⟩
    cases hv
  rintro l b c D X ⟨rfl, xs, hn, rfl, hb, hv⟩
  dsimp only
  have hp : (∏ f ∈ xs.toFinset, f) = xs.prod := by simp [List.prod_toFinset _ hn]
  have hgt : ∀ x ∈ xs, 1 < x := fun x hx => (hb x hx).1
  have hprod_pos : 0 < xs.prod := by
    rw [← hp]
    exact Finset.prod_pos fun f hf => by
      have := hgt f (List.mem_toFinset.mp hf)
      omega
  cases hv with
  | base hbase =>
    left
    rw [hp]
    omega
  | @step _ _ _ _ z H M a hok hch =>
    unfold checkNode at hok
    simp only [Bool.and_eq_true, nble_t, nblt_t, nbeq_t, nadd, nsub, nmul,
      listProd_eq, listSum_eq] at hok
    obtain ⟨hz44, hz72, hH2, hMpos, hlen, hDK, hfloor, hbud, hcong, hcharge⟩ := hok
    let cost : ℕ → ℚ := fun f => (lookupNat xs a f : ℚ) / (M : ℚ)
    right
    refine ⟨z, H, eFor z, cost, 2 / ((H : ℚ) - 1),
      two_le_eFor z, hH2, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]
      have hKpos : (0 : ℚ) < ((3 * xs.prod : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 3 * xs.prod)
      have hDKQ : (D : ℚ) ≤ 2 * ((3 * xs.prod : ℕ) : ℚ) := by
        have : D ≤ 2 * (3 * xs.prod) := by omega
        exact_mod_cast this
      have hdiv : (D : ℚ) / ((3 * xs.prod : ℕ) : ℚ) ≤ 2 := (div_le_iff₀ hKpos).mpr hDKQ
      linarith
    · intro f hf
      have hmem := lookupNat_mem hn hlen (List.mem_toFinset.mp hf)
      have hle : 2 * M ≤ lookupNat xs a f * (H - 1) := checkFloor_sound hfloor _ hmem
      have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
      have hH1posQ : (0 : ℚ) < ((H : ℚ) - 1) := by
        have : (1 : ℚ) < (H : ℚ) := by exact_mod_cast (by omega : 1 < H)
        linarith
      have hleQ : (2 : ℚ) * (M : ℚ) ≤ (lookupNat xs a f : ℚ) * ((H : ℚ) - 1) := by
        have h1 : ((2 * M : ℕ) : ℚ) ≤ ((lookupNat xs a f * (H - 1) : ℕ) : ℚ) := by exact_mod_cast hle
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ H)] at h1
        simpa using h1
      change 2 / ((H : ℚ) - 1) ≤ (lookupNat xs a f : ℚ) / (M : ℚ)
      rw [div_le_div_iff₀ hH1posQ hMposQ]
      exact hleQ
    · intro k
      exact (eFor_sound hz44 k).imp_right Or.inl
    · intro j U hU hj hlo hhi hm hq
      have hj1 : j.val = 1 := by have := j.isLt; omega
      rw [hj1] at hlo hhi hm hq
      simp only [show (2 : ℕ) ^ 1 * 3 ^ 1 = 6 by decide] at hlo hhi hm hq
      unfold checkCong at hcong
      simp only [nadd, nsub] at hcong
      by_cases hfast : max (z - 1) H < 2097152 ∧ 1 < min (b + 1) z
      · rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hhi hfast.1)] at hm
        omega
      · have hbf : (Nat.blt (max (z - 1) H) 2097152 && Nat.blt 1 (min (b + 1) z)) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases h1 : max (z - 1) H < 2097152
          · right; exact (nblt_f 1 (min (b + 1) z)).mpr (fun h2 => hfast ⟨h1, h2⟩)
          · left; exact (nblt_f (max (z - 1) H) 2097152).mpr h1
        rw [hbf, cond_false] at hcong
        cases sieve : MathFleet.W406.Congruence256.avoids xs with
        | true => exact (MathFleet.W406.Congruence256.finite_sound hn sieve (Finset.mem_powerset.mp hU)) hm
        | false =>
          have passed : checkCongRec (min (b+1) z) (max (z-1) H) xs 1 = true := by
            simpa only [sieve,cond_false] using hcong
          have hres := checkCongRec_sound hgt le_rfl passed (Finset.mem_powerset.mp hU)
          simp only [one_mul] at hres
          exact hres hlo hhi hm hq
    · intro k j U hU hk hlo hhi hq hnon
      have hj0 : j.val = 0 := by have := j.isLt; omega
      have hne : U.Nonempty := hnon.resolve_left (by simp)
      simp only [hj0, pow_zero, mul_one, Nat.cast_zero, zero_mul, zero_add] at hlo hhi hq ⊢
      have hp1 : 1 < ∏ f ∈ U, f := by
        obtain ⟨u0, hu0⟩ := hne
        have hu0gt : 1 < u0 := hgt u0 (List.mem_toFinset.mp (Finset.mem_powerset.mp hU hu0))
        have hrest : 1 ≤ ∏ f ∈ U.erase u0, f :=
          Finset.one_le_prod' fun f hf => by
            have := hgt f (List.mem_toFinset.mp (Finset.mem_powerset.mp hU (Finset.mem_of_mem_erase hf)))
            omega
        rw [← Finset.mul_prod_erase U _ hu0]
        nlinarith
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.val ≠ 0)
      rw [hj'] at hlo hhi hq ⊢
      have heq : 2 ^ (j' + 1) * (∏ f ∈ U, f) = 2 ^ j' * (2 * (1 * (∏ f ∈ U, f))) := by ring
      have hnat := checkChargesRec_sound hn hlen hgt le_rfl hcharge (Finset.mem_powerset.mp hU) (by simpa using hp1) j'
      simp only [heq] at hlo hhi hq
      have hMle := hnat hlo hhi hq
      simp only [zero_add, ← heq] at hMle hq
      set q := 2 ^ (j' + 1) * (∏ f ∈ U, f) - 1
      have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hMpos
      have hq1 : 1 < q := hq.one_lt
      have hq1posQ : (0 : ℚ) < ((q : ℚ) - 1) := by
        have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
        linarith
      have hsumQ : (∑ f ∈ U, cost f) = ((∑ f ∈ U, lookupNat xs a f : ℕ) : ℚ) / (M : ℚ) := by
        simp only [cost, ← Finset.sum_div, Nat.cast_sum]
      rw [hsumQ, div_le_div_iff₀ hq1posQ hMposQ]
      have hMleQ : ((2 * M : ℕ) : ℚ) ≤ (((∑ f ∈ U, lookupNat xs a f) * (q - 1) : ℕ) : ℚ) := by
        exact_mod_cast hMle
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)] at hMleQ
      simpa using hMleQ
    · rw [hp]
      have hsumQ : (∑ f ∈ xs.toFinset, cost f) = (a.sum : ℚ) / (M : ℚ) := by
        simp only [cost, ← Finset.sum_div, ← Nat.cast_sum, sum_lookupNat_eq hn hlen]
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_one, hsumQ]
      have hKpos : 0 < 3 * xs.prod := by omega
      have hDK' : D < 2 * (3 * xs.prod) := by omega
      have hbud' :
          ((eDen z * M * (2 * (3 * xs.prod)) +
            (8 * max 2097153 (min H (6 * z - 1)) * M * (2 * (3 * xs.prod)) +
              a.sum * max 2097153 (min H (6 * z - 1)) * eDen z * (2 * (3 * xs.prod)))) * P100 +
            max 2097153 (min H (6 * z - 1)) * eDen z * M * (2 * (3 * xs.prod))) <
          (2 * (3 * xs.prod) - D) * max 2097153 (min H (6 * z - 1)) * eDen z * M * P100 := by
        have h6 : 2 * (3 * xs.prod) = 6 * xs.prod := by ring
        rw [h6]
        exact hbud
      exact budget_rat_of_nat hKpos hDK' hMpos hbud'
    · intro k j U hU hk hlo hhi hq hex
      have hj0 : j.val = 0 := by have := j.isLt; omega
      simp only [hj0, Nat.sub_zero, pow_zero, mul_one] at hlo hhi hq hex ⊢
      set y := 2 ^ k.val * (∏ f ∈ U, f) - 1
      have hdisj : ∀ x ∈ xs, x ∉ ([] : List ℕ) := by simp
      have hy1 : y = 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 := by simp [y]
      let lower := activeLower l b D xs
      let search := if lower < y then lower else b
      have search_lt : search < y := by dsimp only [search]; split <;> omega
      have hlo1 : search < 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 := hy1 ▸ search_lt
      have hhi1 : 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 < z := hy1 ▸ hhi
      have hq1 : (2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1).Prime := hy1 ▸ hq
      have hex1 : 2 ^ k.val * (1 * (∏ f ∈ U, f)) - 1 ∉ ({23, 137, 547} : Finset ℕ) := hy1 ▸ hex
      obtain ⟨vs', hmem, hset, hnv⟩ :=
        genChildrenRec_complete hz72 hn List.nodup_nil hdisj hgt le_rfl
          (Finset.mem_powerset.mp hU) hk hlo1 hhi1 hq1 hex1
      rw [← hy1] at hmem
      have hset' : vs'.toFinset = xs.toFinset \ U := by simpa using hset
      have hvb : ∀ f ∈ vs', 1 < f ∧ f ≤ b := by
        intro f hf
        have hf' := List.mem_toFinset.mpr hf
        rw [hset'] at hf'
        exact hb f (List.mem_toFinset.mp (Finset.mem_sdiff.mp hf').1)
      have hnodup : (y :: vs').Nodup := List.nodup_cons.mpr
        ⟨fun hy => (not_le_of_gt hlo) (hvb y hy).2, hnv⟩
      have seteq : (y :: vs').toFinset = insert y (xs.toFinset \ U) := by
        ext f
        simp [hset']
      refine ⟨rfl, y :: vs', hnodup, seteq, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨hq.one_lt, le_rfl⟩
        · obtain ⟨hgt', hle'⟩ := hvb f hf'
          exact ⟨hgt', hle'.trans hlo.le⟩
      · by_cases high : lower < y
        · have same : search = lower := if_pos high
          rw [same] at hmem
          have gap : ¬ z ≤ lower+1 := by omega
          apply hch (y, D * 2^k.val, y::vs')
          change (y, D * 2^k.val, y::vs') ∈ genChildren lower D xs z
          simpa only [genChildren, if_neg gap] using hmem
        · cases l with
          | zero =>
            have : ¬ b < y := by simpa [lower,activeLower] using high
            omega
          | succ l =>
            apply Valid.base
            have limit : y ≤ D / (6*xs.prod-D) := by
              have upto : y ≤ max b (D/(6*xs.prod-D)) := by
                simpa [lower,activeLower] using (Nat.le_of_not_gt high)
              exact (le_max_iff.mp upto).resolve_left (by omega)
            have test : (6*xs.prod-D)*y ≤ D := by
              have := (Nat.le_div_iff_mul_le (by omega : 0 < 6*xs.prod-D)).mp limit
              rwa [Nat.mul_comm y] at this
            have fresh : y ∉ xs.toFinset \ U := by
              intro hy
              exact (not_le_of_gt hlo) (hb y (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)).2
            have factor : 2^k.val*(∏ f∈U, f) = y+1 := by
              have hy := hq.one_lt
              dsimp only [y] at hy ⊢
              omega
            have orig := (terminalThreshold (B:=6*xs.prod) (D:=D) (p:=y) (by omega)).2 test
            have test' : (2*(3^(0+1)*(∏ f∈xs.toFinset, f)))*y ≤ D*(y+1) := by
              simpa [hp,←Nat.mul_assoc] using orig
            have child := (successorTerminalIff (c:=0) (D:=D) (j:=0) (k:=k.val)
              le_rfl (Finset.mem_powerset.mp hU) fresh (by simpa using factor)).2 test'
            have pr : (∏ f∈insert y (xs.toFinset \ U), f) = (y::vs').prod := by
              rw [←seteq]
              simp [List.prod_toFinset _ hnodup]
            simpa [pr,←Nat.mul_assoc] using child


/-- The conservative candidate enumeration used by the soundness theorem. -/
abbrev successorList := activeChildren

/-- Boolean compositeness test used to reconstruct numerical witnesses. -/
abbrev compositeTest := isComp

theorem compositeTest_sound {q : ℕ} (h : compositeTest q = true) : ¬ q.Prime :=
  not_prime_of_isComp h

/-- Certified exponent for Mersenne candidates below a streamed cutoff. -/
abbrev certExponent := eFor

theorem certExponent_sound {z : ℕ} (hz : 44 ≤ z) (k : Fin (certExponent z)) :
    2^k.val-1 < z ∨ ¬(2^k.val-1).Prime :=
  eFor_sound hz k

/-- Integer validation of one zero-three charge assignment. -/
abbrev nodeTest := checkNode

/-- Greedy dyadic prices originally implemented by Julian Ibarz. -/
abbrev reconstructedGreedy := greedyA

end MathFleet.W114.ZeroThree

/- Compose independently verified chunks of the zero-three certificate. -/
namespace MathFleet.W114.ZeroThree

abbrev StateValid (s : State) : Prop := Valid s.1 s.2.1 s.2.2.1 s.2.2.2

structure Accepted where
  state : State
  proof : StateValid state

end MathFleet.W114.ZeroThree

/- Check a state-dependent stream of local witnesses and form a proof at the chunk root.
The decoder may choose any prices. Each choice is checked by the verified local rule.
The same successor enumeration drives both decoding and the soundness argument. -/
namespace MathFleet.W114.ZeroThree

structure LocalPrices where
  cutoff : ℕ
  horizon : ℕ
  denominator : ℕ
  numerators : List ℕ

abbrev Child := ℕ × ℕ × List ℕ
abbrev Policy (σ : Type) := State → ℕ → σ → LocalPrices × σ

def checkChildren {α σ : Type} (check : α → σ → Bool × σ) : List α → σ → Bool × σ
  | [], cursor => (true, cursor)
  | child :: rest, cursor =>
    match check child cursor with
    | (false, next) => (false, next)
    | (true, next) => checkChildren check rest next

theorem checkChildren_sound {α σ : Type} {check : α → σ → Bool × σ}
    {P : α → Prop} (sound : ∀ child cursor, (check child cursor).1 = true → P child)
    (children : List α) (cursor : σ) (ok : (checkChildren check children cursor).1 = true) :
    ∀ c ∈ children, P c := by
  induction children generalizing cursor with
  | nil => simp
  | cons c cs ih =>
    cases hv : check c cursor with
    | mk yes next =>
      cases yes with
      | false => simp [checkChildren, hv] at ok
      | true =>
        have hc : P c := sound c cursor (by simp [hv])
        have ht : (checkChildren check cs next).1 = true := by
          simpa only [checkChildren, hv] using ok
        intro t hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hc
        · exact ih next ht t hm

private def arrange (ordered : Bool) (children : List Child) : List Child :=
  if ordered then MathFleet.W406.ProofSort.sort (fun a b => Nat.ble a.1 b.1) children else children

private theorem mem_arrange (ordered : Bool) {c : Child} {cs : List Child} (h : c ∈ cs) :
    c ∈ arrange ordered cs := by
  cases ordered <;> simpa [arrange] using h

def checkPolicyWith {σ : Type} (ordered : Bool) (cuts : List State) (policy : Policy σ)
    (atCut : State → σ → σ) : ℕ → ℕ → ℕ → List ℕ → ℕ → σ → Bool × σ
  | 0, _, _, _, _, cursor => (false, cursor)
  | l+1, b, D, xs, prior, cursor =>
    if (l+1, b, D, xs) ∈ cuts then (true, atCut (l+1,b,D,xs) cursor)
    else if 6 * xs.prod ≤ D then (true, cursor)
    else
      let (r, next) := policy (l+1,b,D,xs) prior cursor
      if nodeTest b D xs r.cutoff r.horizon r.denominator r.numerators then
        checkChildren (fun child reader =>
          checkPolicyWith ordered cuts policy atCut l child.1 child.2.1 child.2.2 r.cutoff reader)
          (arrange ordered (successorList l b D xs r.cutoff)) next
      else (false, next)

theorem checkPolicyWith_sound {σ : Type} (ordered : Bool) {cuts : List State}
    (cutValid : ∀ s ∈ cuts, StateValid s) (policy : Policy σ) (atCut : State → σ → σ) :
    ∀ l b D xs prior cursor,
    (checkPolicyWith ordered cuts policy atCut l b D xs prior cursor).1 = true → Valid l b D xs := by
  intro l
  induction l with
  | zero => simp [checkPolicyWith]
  | succ l ih =>
    intro b D xs prior cursor ok
    by_cases hc : (l+1,b,D,xs) ∈ cuts
    · exact cutValid _ hc
    by_cases ht : 6 * xs.prod ≤ D
    · exact Valid.base ht
    cases hp : policy (l+1,b,D,xs) prior cursor with
    | mk r next =>
      cases hj : nodeTest b D xs r.cutoff r.horizon r.denominator r.numerators with
      | false => simp [checkPolicyWith, hc, ht, hp, hj] at ok
      | true =>
        let check := fun (child : Child) (reader : σ) =>
          checkPolicyWith ordered cuts policy atCut l child.1 child.2.1 child.2.2 r.cutoff reader
        have pass : (checkChildren check (arrange ordered (successorList l b D xs r.cutoff)) next).1 = true := by
          simpa [checkPolicyWith, hc, ht, hp, hj, check] using ok
        have sub := checkChildren_sound (P := fun t => Valid l t.1 t.2.1 t.2.2)
          (check := check) (fun t reader yes => ih _ _ _ _ _ yes) _ _ pass
        exact Valid.step hj (fun t hm => sub t (mem_arrange ordered hm))

abbrev checkPolicy {σ : Type} (cuts : List State) (policy : Policy σ) :=
  checkPolicyWith false cuts policy (fun _ cursor => cursor)

theorem checkPolicy_sound {σ : Type} {cuts : List State}
    (cutValid : ∀ s ∈ cuts, StateValid s) (policy : Policy σ) :
    ∀ l b D xs prior cursor,
    (checkPolicy cuts policy l b D xs prior cursor).1 = true → Valid l b D xs :=
  checkPolicyWith_sound false cutValid policy (fun _ cursor => cursor)

theorem verifyPolicyChunk {σ : Type} (s : State) (cuts : List Accepted)
    (policy : Policy σ) (prior : ℕ) (cursor : σ)
    (ok : (checkPolicy (cuts.map Accepted.state) policy s.1 s.2.1 s.2.2.1 s.2.2.2 prior cursor).1 = true) :
    StateValid s := by
  apply checkPolicy_sound (cuts := cuts.map Accepted.state) ?_ policy _ _ _ _ _ _ ok
  intro t ht
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
  exact p.proof

theorem verifyOrderedChunk {σ : Type} (s : State) (cuts : List Accepted)
    (policy : Policy σ) (atCut : State → σ → σ) (prior : ℕ) (cursor : σ)
    (ok : (checkPolicyWith true (cuts.map Accepted.state) policy atCut
      s.1 s.2.1 s.2.2.1 s.2.2.2 prior cursor).1 = true) : StateValid s := by
  apply checkPolicyWith_sound true (cuts := cuts.map Accepted.state) ?_ policy atCut _ _ _ _ _ _ ok
  intro t ht
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
  exact p.proof

end MathFleet.W114.ZeroThree

/- Reconstruct local integer charges from a cutoff and the factors at a state.
Only the first candidate of each subset can impose its largest charge. The
verified checker tests the resulting prices against every required candidate. -/
namespace MathFleet.W114.ZeroThree

def ceilQuot (a b : ℕ) : ℕ := (a+b-1)/b

def baseHorizon (b D : ℕ) (xs : List ℕ) : ℕ :=
  let twice := 6 * xs.prod
  max 1024 (max (4*(b+1)) (ceilQuot (128*(xs.length+1)*twice) (twice-D)))

def priceScale (D : ℕ) (xs : List ℕ) : ℕ :=
  let twice := 6 * xs.prod
  2 ^ (24 + (ceilQuot twice (twice-D)).log2)

private structure ChargeUse where
  q : ℕ
  mask : ℕ
  count : ℕ

private def firstUse (H target floorCharge : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, v =>
    let q := v-1
    if H < q || target ≤ floorCharge*(q-1) then 0
    else if compositeTest q then firstUse H target floorCharge fuel (2*v)
    else q

private def collectGroups (z H target lo : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → List ChargeUse → List ChargeUse
  | [], p, mask, _, count, acc =>
    if count=0 then acc
    else
      let v := 2*p
      let lower := v*2^((ceilQuot (z+1) v).log2)
      let q := (if lower ≤ z then 2*lower else lower)-1
      if H<q || target ≤ count*lo*(q-1) then acc else ⟨q,mask,count⟩::acc
  | x::xs, p, mask, bit, count, acc =>
    let rest := collectGroups z H target lo xs p mask (2*bit) count acc
    if H<2*p*x-1 then rest
    else collectGroups z H target lo xs (p*x) (mask+bit) (2*bit) (count+1) rest

private def totalAtMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, m => (if m%2=1 then x else 0) + totalAtMask xs (m/2)

private def raiseMask (amount : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::xs, m => (if m%2=1 then max amount x else x) :: raiseMask amount xs (m/2)

private def addMask (amount : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::xs, m => (if m%2=1 then x+amount else x) :: addMask amount xs (m/2)

private def extremeIndex (largest : Bool) : List ℕ → ℕ → ℕ → Option (ℕ × ℕ) → ℕ
  | [], _, _, best => (best.getD (0,0)).2
  | x::xs, mask, i, best =>
    let take := mask%2=1 && match best with
      | none => true
      | some (y,_) => if largest then y<x else x<y
    extremeIndex largest xs (mask/2) (i+1) (if take then some (x,i) else best)

private def increaseAt (amount : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, x::xs => (x+amount) :: xs
  | i+1, x::xs => x :: increaseAt amount i xs

private structure Pending where
  first : List ChargeUse
  front : List ChargeUse
  back : List ChargeUse

private def nextGroup (p : Pending) : Option (ChargeUse × Pending) :=
  let (front,back) := if p.front.isEmpty then (p.back.reverse,[]) else (p.front,p.back)
  match p.first, front with
  | [], [] => none
  | g::gs, [] => some (g,⟨gs,[],back⟩)
  | [], g::gs => some (g,⟨[],gs,back⟩)
  | x::xs, y::ys =>
    if x.q ≤ y.q then some (x,⟨xs,front,back⟩) else some (y,⟨p.first,ys,back⟩)

/-- Doubling the lowest current candidate appends at the end of the advancement queue.
A covered support needs no further compositeness tests. -/
private def priceLoop (xs : List ℕ) (H target mode : ℕ) :
    ℕ → Pending → List ℕ → List ℕ
  | 0, _, a => a
  | fuel+1, pending, a =>
    match nextGroup pending with
    | none => a
    | some (g,rest) =>
      let paid := totalAtMask a g.mask
      if target ≤ paid*(g.q-1) then priceLoop xs H target mode fuel rest a
      else if compositeTest g.q then
        let q := 2*g.q+1
        let back := if H<q then rest.back else {g with q := q}::rest.back
        priceLoop xs H target mode fuel {rest with back := back} a
      else
        let updated := if mode=0 then raiseMask (ceilQuot target ((g.q-1)*g.count)) a g.mask
          else if mode=4 then addMask (ceilQuot (ceilQuot target (g.q-1)-paid) g.count) a g.mask
          else increaseAt (ceilQuot target (g.q-1) - paid)
            (extremeIndex (mode==3 || mode==5) xs g.mask 0 none) a
        priceLoop xs H target mode fuel rest updated

def recoverPrices (xs : List ℕ) (z H scale mode : ℕ) : List ℕ :=
  let target := 2*scale
  let lo := ceilQuot target (H-1)
  let floor := xs.map fun _ => lo
  if mode=1 then floor
  else
    let groups := MathFleet.W406.ProofSort.sort (fun a b => Nat.ble a.q b.q)
      (collectGroups z H target lo xs 1 0 1 0 [])
    priceLoop xs H target mode (128*groups.length+1) ⟨groups,[],[]⟩ floor

/-- First candidate and sparse vector primitives shared by positive-three charge recovery. -/
abbrev firstCandidate := firstUse
abbrev maskTotal := totalAtMask
abbrev maskRaise := raiseMask
abbrev maskAdd := addMask
abbrev maskExtreme := extremeIndex
abbrev addPrice := increaseAt

end MathFleet.W114.ZeroThree

/- State-dependent certificate for the zero-three descendants of 43 to 61. -/
namespace MathFleet.W114.ZeroThree.Branch61Compact
open MathFleet.W114.ZeroThree

private def cutoffs : Array ℕ := #[1048574,4194272,5350232,6749384,16777184,36803072,67108352,2147483648,255852512,536866808,4710218168,10957255808,21914511614,5557263872,16374560768,290258432,31981568,7995392,15990782,9432062,18864122,54001664,33554168,70155854,17290814,212762624,1073733344,2147477504,2322071552,8979949184,8588877824,255850592,511701182,2533340288,18576572408,594450317024,566912,90166184,633335072,721329464,549686607872,92341796864,68718952448,205881344,2046820352,704106179072,72555878,53995064,1048448,2096894,4716032,150912968,63963008,2046816224,524288,579584,699008,22368254,127926014,22368224,4636664,4716014,2358008,6230528,11184128,33292034,150912512,6380048288,4261412864,593492864,9288242144,2322060512,19316801408,8522760704,37152968192,72564392,1186985984,262112,341864,5469824,12766802,499712,524222,290257568,150912722,26162,31232,48674,52322,131072,24338,210944,167864,1983104,71882,23752424,13393928,49451768,98903534,75456488,428605664,1236728,1685504,2473454,5947244,33548288,9636572888,144953258,37224164,66572384,36238304,297793304,9233408,1914730898,101803454,148897664,25010144,2042610464,16340961632,137437872128,1204572098,314128658,628257314,1191172964,1163264,1994624,4425572,1191178928,102598472,53179304,214059008,212716958,255311744,9059552,36254254658,296863367168,579811328,4084987904,18553962464,1150563104,37107924992,32679903104,44957788424,400162472,19633184,5065660994,27399536768,120824005664,274842779714,1191032384,2863132544,30635702528,324161491328,876785176544,35184094183424,274842779648,18907603028,37815206054,45083264,80416936064,1017827144,532610822,297758948,289905632,283112,4727500832,37820006648,1132448,15584,390752,144272,97688,154592,2795522,1397762,5591042,357826688,48848,128,152,284,488,824,8192,16382,147074,1176584,147730424,968328632,295460864,18466304,18824264,6647624,24422,608,1214]
private def explicitPrices : Array (List ℕ) := #[[16406,2097157,956018,148964,4400583,651543,16406,524293],[16339,16339,4194339,2537303,1286716,286246,16339,116573],[26497,32769,26497,1048585,26497,1065097,11267693,26497],[3730310,24426,4194339,2537303,1286716,286246,24426,1048579],[29317,29317,224680,1348281,3186910,29683,8389649],[22201,1897077,22201,1550764,2411152,1319168,1048707],[2097161,17450,40722,448837,3838242,17450,3794154,524293,17450],[18622,40722,3838242,18622,3794154,524293,932578],[1865148,4194337,5660492,31418,31418,31418],[19797,1048585,841821,465662,6779283,19797,2097537,32769,19797],[20203,20203,105227,2916120,371092,20203,131073,20203,8388675],[13835,13835,16387,61933,13835,2113666,373830,186513,65537],[2097169,19832,2089864,760602,5531240,19832,19832,32769,275619],[2097169,25001,4194313,2732668,3559174,25001,25001,472599,275619],[19128,19128,19128,992142,1922705,99037,7462584,19128,19128],[21639,21639,21639,6779283,1301597,841821,1048585,21639],[2097169,17979,1887699,2307472,780478,17979,17979],[1048585,2204953,25412,1814445,2609340,4194825,238167]]

private def rowPolicy : Policy ℕ := fun s _ cursor =>
  let head := cursor % 2048
  let next := cursor / 2048
  let code := head % 256
  let mode := (head / 256) % 4
  let b := s.2.1
  let D := s.2.2.1
  let xs := s.2.2.2
  let z := if code = 0 then b+1 else (cutoffs[code-1]?).getD 0
  let H := baseHorizon b D xs * (if head < 1024 then 1 else 16)
  let scale := priceScale D xs
  if mode = 3 then
    (⟨z,H,scale,(explicitPrices[next%64]?).getD []⟩, next/64)
  else
    let a := recoverPrices xs z H scale (if mode = 0 then 0 else mode+1)
    (⟨z,H,scale,a⟩,next)

/- Each proof reuses the original W114 field order, prices, and successors. -/
private def factors : Array ℕ := #[127,43,131071,823,15583,71,524287,151,262111,154591,4831,8191,61,103,1048573,487,524221,71881,1048447,1163263,210943,16381,283,283111,699007,1236727,1994623,4194271,294751,1685503,5503,13183,2096893,781567,48673,144271,1132447,36067,499711,579583,36803071,67108351,191,50263,566911,2473453,4716031,7995391,16777183,31981567,33554167,35077927,148897663,19,9661,24337,341863,2358007,4636663,19633183,13,113,257,383,12211,20983,147073,335743,1397761,5350231,9059551,9432061,11184127,13393927,54001663,255311743,314128657,721329463,18907603027]

private def unpackFactors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, code =>
    if code = 0 then [] else
      (factors[code % 128 - 1]?).getD 0 :: unpackFactors fuel (code / 128)

private def unpackState (code : ℕ) : State :=
  let xs := unpackFactors 9 (code / 16384)
  (code % 64, xs.foldl max 0, 2 ^ (code / 64 % 256), xs)

private abbrev AcceptedAt (s : State) (cursor : ℕ) (cuts : List Accepted) : Prop :=
  (checkPolicy (cuts.map Accepted.state) rowPolicy s.1 s.2.1 s.2.2.1 s.2.2.2 0 cursor).1 = true

private structure Checked (s : State) where
  cursor : ℕ
  cuts : List Accepted
  passed : PLift (AcceptedAt s cursor cuts)

private def C (s : State) (cursor : ℕ) (cuts : List Accepted)
    (ok : PLift (AcceptedAt s cursor cuts) := by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : Checked s :=
  ⟨cursor,cuts,ok⟩

private abbrev D (code : ℕ) := @C (unpackState code)

private def A {s : State} (q : Checked s) : Accepted :=
  ⟨s,verifyPolicyChunk s q.cuts rowPolicy 0 q.cursor q.passed.down⟩

namespace Checkpoints

noncomputable def p0 := D 0x682070212a96e2 0x2a0000a41181d000074040080000a005026 []
noncomputable def p1 := D 0x120870806d14a3 0x200002b0000880402600009c13018 [A p0]
noncomputable def p2 := D 0x290620682132dae2 0x21040000040000100b4000000100201681a []
noncomputable def p3 := D 0x9043470806a5623 0xd0000500000400805002816026 [A p2]
noncomputable def p4 := D 0x32062070212a5ae2 0x1101d05c0001700003a0000e81d []
noncomputable def p5 := D 0x9240870806c98a3 0xd000000038040000100a00d026 [A p4]
noncomputable def p6 := D 0x3103868224253e4 0x9803807 [A p1,A p3,A p5]
noncomputable def p7 := D 0x240870c06e94a3 0x200502f00e01c0002f0000000400a00e05800007 []
noncomputable def p8 := D 0x63040d24b5464 0x60000401a0060000180b81406600819031 []
noncomputable def p9 := D 0x31820702249d5e4 0x1b03500005c0000300400003031 []
noncomputable def p10 := D 0x3024206035ac5ea1 0x800000003c0000e0100000680c21600005009 []
noncomputable def p11 := D 0x7243440c06b5923 0x440000001001c03005 [A p10]
noncomputable def p12 := D 0x38349074319b60 0x8000000602e0000300003001803017 []
noncomputable def p13 := D 0x1c1c0890742bdce0 0xb0060000000b006 []
noncomputable def p14 := D 0xe081c0890742c1ee0 0xb00600c0000401b02c000000080340580b00002c0180b817 []
noncomputable def p15 := D 0x1087240868e1071aa1 0x50000180b80002e0000b81900005c02805 [A p12,A p13,A p14]
noncomputable def p16 := D 0x3426207021ea9c60 0x3c0000f00003c07c0001e0000780e8000100700001a []
noncomputable def p17 := D 0x7821a3840326a5ba1 0x420800d0000340000d007 []
noncomputable def p18 := D 0x191306207021ea6060 0x2203a0000f8000000001202303e0000f8220000880e81d []
noncomputable def p19 := D 0x9831038682243d962 0x1c0001a000068038000340000c016 [A p16,A p17,A p18]
noncomputable def p20 := D 0x18c1038682241d764 0x180002c0180a80002a0500000502604806060080000400040c01001 [A p11,A p15,A p19]
noncomputable def cut21 := D 0x120434708180d2a5 0x20000c00300000c01001025 [A p6,A p7,A p8,A p9,A p20]
noncomputable def p22 := D 0x1106041153aa1aa1 0x5c1e0000780001e03e0000f401039 []
noncomputable def p23 := D 0xe950404b83223dce0 0xd81700005c1d0410000f82000007c130007c0b3f []
noncomputable def p24 := D 0x18910208a9d76aa39d 0x1142380801011800046000114000440100200000a []
noncomputable def p25 := D 0x8830208a9d0eee01f 0x12c248000941200004908a1200000801010c21842 [A p24]
noncomputable def p26 := D 0x39d2a0808322a1f60 0x14228000861300b841 [A p25]
noncomputable def p27 := D 0x190e2419550ea19f 0x2681700005c1e00000e0f00280000e0f00283e []
noncomputable def p28 := D 0xe950404b83121dc62 0x3f0020000001702e1041f03e0000f81e83f0000141e8020000fc00001 [A p27]
noncomputable def cut34 := D 0x9065c0822a757a3 0x3c00a0000106c001f8000720001c838 [A p22,A p23,A p26,A p28]
noncomputable def p30 := D 0x392a08083129da62 0x3801000004000000360ec1a8170740001d0050040001c837 []
noncomputable def p31 := D 0x9060410d2ae5723 0x20e4000070220f0000020000041b837 [A p30]
noncomputable def p32 := D 0x9065c0882b11823 0x8380000f4010000020dc000020020dc1b837 []
noncomputable def p33 := D 0x14110620aa70e6631f 0x808c0002303b00e0000380009a0d400005 []
noncomputable def p34 := D 0x4832e041082a9d9a3 0x10720e40003a0820f40100100000800a390000e41c037 [A p33]
noncomputable def p35 := D 0xa881a080970625664 0x720e000000200008008010720001c037 [A p31,A p32,A cut34,A p34]
noncomputable def p36 := D 0x1518080970675664 0x64004188390000e400038 []
noncomputable def p37 := D 0x91c0809706754e4 0x1c0380000041c0000000041c8391d9b837 []
noncomputable def p38 := D 0x197020868e10253a5 0x1000000001c03706e0001b8000a614c800372000000003906e0dca98cc001b953 [A p37]
noncomputable def cut47 := D 0x6081c341012e0d266 0x1c0000720e01b8000000dc1b8000000e41b83706e4008003700000029052 [A p35,A p36,A p38]
noncomputable def p40 := D 0x7182010158a1664 0x140003a00a1441e8320000141e801 []
noncomputable def p41 := D 0x2c2e04108181d3a5 0x1e0500000c80088c0000831 [A p40]
noncomputable def p42 := D 0x18201012eb0ee6 0x781401c8000640c41c8010640c41c838 [A p41]
noncomputable def p43 := D 0x2a206822425264 0x260060000000c0060020dc1b837 []
noncomputable def p44 := D 0x546022475264 0x98018000540001301f90000c0fc00837 []
noncomputable def p45 := D 0x24086881855125 0x190010620dc000320000041b837 [A p43,A p44]
noncomputable def p46 := D 0x2470224750e4 0x507e0000080002c0181f83e07e09400025 []
noncomputable def p47 := D 0x1220702249d2e4 0x104a000080000aa0180280000200012837 []
noncomputable def p48 := D 0x182070d0448e66 0x4a0000083706e0000082506e0dc0002506e0000083104a0dc00052 [A p45,A p46,A p47,A cut21]
noncomputable def cut49 := D 0x17020868e1030e27 0x2980009e000298520000dc2985215a7100000000a784e [A p42,A p48,A cut47]
noncomputable def p50 := D 0x1203a30729960 0x8014000328070000200000a00019432015 []
noncomputable def p51 := D 0xe8d00106bd862 0x680000500006818c0380000e0003110c000a861 [A p50]
noncomputable def p52 := D 0x38050230ebd9a1 0x4062 []
noncomputable def p53 := D 0x1c02210230ec1ba1 0x8000400003605c00063000024310000c618831017 []
noncomputable def p54 := D 0x7468040d0271762 0x60000188310170000000b80002e04430005 [A p52,A p53]
noncomputable def p55 := D 0x30234420461d623 0x130c20003000000e01400012 [A p51,A p54]
noncomputable def cut56 := D 0x8040d02e0ce6 0x1d83502e0000b80006a0081b8000000dc29058 [A p55]
noncomputable def p57 := D 0xe1e1e588065d262db 0x40000d60200401c000000040000100700e017 []
noncomputable def p58 := D 0x3cb1002083040669bdf 0x3614c00b512da40006900400001068 [A p57]
noncomputable def p59 := D 0x79620043034ab9d5d 0x70001c0368000de1bc0006e0000200406e00001c3706d []
noncomputable def p60 := D 0x3c51620041040651e9f 0xd40e8208000001cc038000e40003516a00400001067 []
noncomputable def p61 := D 0xc2060404816143db20 0x170d41c4010000d400833067 [A p58,A p59,A p60]
noncomputable def p62 := D 0x3830c048161495c20 0x5000000350000001d03786f00001c378000dc1bc350020cc00034066 []
noncomputable def p63 := D 0x111620042030e69d9f 0x3b00001401c0000001001c0000002e1a83a87500400001068 []
noncomputable def p64 := D 0x78308048164469dde 0x6a00001c000792001ec3d00001401c000730001e40396a []
noncomputable def p65 := D 0x38308048161489ce0 0x1e03b86e02e0003701700419c00067 [A p63,A p64]
noncomputable def p66 := D 0x1c18404048161451e60 0x1a8000170101d00b80002e0000b86a0d40140100000400034066 []
noncomputable def p67 := D 0xc9620182030e69d5f 0x1e43e01700005c0280007801401068 []
noncomputable def p68 := D 0xc8a2c402030e5201f 0x280380007801400002 []
noncomputable def cut73 := D 0x28b100208304061dae1 0x680ce0003503c0ce00033866 [A p61,A p62,A p65,A p66,A p67,A p68]
noncomputable def p70 := D 0x22282060a65620 0xfe0001e0680d01f8000000fc0001e0680001a033867 []
noncomputable def p71 := D 0x79108181010a69a1e 0x810002001d041 []
noncomputable def p72 := D 0x281041820a223d95f 0x2081d0410fe0003787e [A p71]
noncomputable def p73 := D 0x70a0430a2295a5f 0x28000de0143887e []
noncomputable def p74 := D 0x385020820a2251c9f 0x1f8000810740142087e []
noncomputable def p75 := D 0xd110c080850e79c9e 0x40050000142087f []
noncomputable def p76 := D 0x385020830422699df 0x740001d00010a210028410d00003f868 [A p75]
noncomputable def p77 := D 0x88a08181010a1d920 0x1f8000830ea0143a87e0000143f867 [A p72,A p73,A p74,A p76]
noncomputable def cut91 := D 0x502083041445461 0xd01f8338660000003407e0fc1980007e0001a03f0660cc00033866 [A p70,A p77]
noncomputable def p79 := D 0x362409834d5c9d 0x102340008c00022c0008a0f60003d87a []
noncomputable def p80 := D 0x30280851251860 0x890f42140002911021c0004510c1a00007e [A p79]
noncomputable def p81 := D 0x181418085121d9a0 0x50e200002871 []
noncomputable def p82 := D 0x7890a041041451c9f 0xe820800010070208680001a03f067 []
noncomputable def p83 := D 0x5040c08085123d920 0x680d01f8340000fc000388680001a033066 [A p82]
noncomputable def p84 := D 0x714100851289ae0 0x3f0680d000034067000000028680fc1f800067 []
noncomputable def p85 := D 0x19121420a0e51e1f 0x1f8000740780140000500001434067 []
noncomputable def p86 := D 0x191214304143dadf 0x10a1d01e07e0001f81e0000781fc34067 []
noncomputable def p87 := D 0x714103051265aa0 0xd00003f80010a0001e0680d01f800067 [A p85,A p86]
noncomputable def p88 := D 0x4850208304141d8e1 0x3407e0fc1980007e0001a03f0660cc00033866 [A p83,A p84,A p87]
noncomputable def cut93 := D 0xa08181010a25422 0xe22184300010c1a0000680cc000000000ce1983e87d [A cut91,A p80,A p81,A p88]
noncomputable def p90 := D 0x3c363c214673a619 0x2280408a11402045008 []
noncomputable def p91 := D 0x1e1b1e2410428ce49b 0x2400000001000045008010020000080380000e00003806c42885 [A p90]
noncomputable def p92 := D 0x5018404045891e6e15e 0x4c0000008f11c0200008e0002380400810a0000b802 [A p91]
noncomputable def cut97 := D 0x3c48516041040651f9f 0x5b0000000004008000000040080380002087e [A p92]
noncomputable def p94 := D 0x33442c0913d3219b 0x8a2704a0001362684c88e12823804008 []
noncomputable def p95 := D 0x11061030b0a65920 0xf00003c0fe008000170780080007e []
noncomputable def p96 := D 0x1c0e2c104373df9d 0x1509e []
noncomputable def p97 := D 0x6c8840c0808b0e71f1e 0x8009d [A p96]
noncomputable def p98 := D 0x1c28b02083032279edf 0x1b0380000e001ce722000000070da00003891 []
noncomputable def p99 := D 0x441840c0808b0a1dc20 0x3a00a00002a7f0000004286d0740001d00000a0140007f [A p97,A p98]
noncomputable def cut112 := D 0x28b02083040645761 0x41f93380003605c0107e0001f8000000de05c488020fc0003f067 [A p94,A p95,A p99]
noncomputable def p101 := D 0x1806045851251b60 0x20000000e801c00091 []
noncomputable def p102 := D 0xc2060404585123dc20 0x63000040000106f0000004286f0de000388000fe0080007e [A cut97]
noncomputable def p103 := D 0x3830c045851295d20 0x1bc0b8000de0003a0000e81bc0b8910041f80007e []
noncomputable def p104 := D 0xda2122c0873c7239d 0x490450002544a08e000238498922100000d817 []
noncomputable def p105 := D 0xc890a2c2030e5211f 0x810001d03a01700005c1e002 []
noncomputable def p106 := D 0xf070618589326e21e 0x200009811425c0008a00025c4b0070001b40003c []
noncomputable def p107 := D 0x38308185851265da0 0xe0004087f0000000000002e0f01e07f0fe00001002 [A p105,A p106]
noncomputable def p108 := D 0x2428b0208304061dbe1 0xd6000083f0000fc0000b8751220080009100a000010000041f800067 [A p102,A p103,A p104,A p107]
noncomputable def cut113 := D 0x1840c0808b0a25722 0x5c000910e20080007f004000000000fc19c3e87d [A cut112,A p101,A p108]
noncomputable def p110 := D 0xf05020830c3471bdf 0x10000150a001006c0001b00027c00071 []
noncomputable def p111 := D 0xd0318181010a79aa0 0x38000001b40007f [A p110]
noncomputable def p112 := D 0x281041820c06697e1 0xda0e80009f082000388020000001d0410fe0003f802 [A p111]
noncomputable def p113 := D 0xa0a0420c0689921 0x7500001c00002 []
noncomputable def p114 := D 0xa0a0430c0695861 0x6f0e20003880200010800002 []
noncomputable def p115 := D 0x505020820c0651aa1 0xe820800082008000170741040107e []
noncomputable def p116 := D 0x1840c080851485920 0xe800008000288000170820002087f []
noncomputable def p117 := D 0x1306180851495a20 0x28c378000001c00386f []
noncomputable def p118 := D 0x9830c080851479ba0 0x1720007c0406c00005c000070827b7f []
noncomputable def p119 := D 0x98308181010a699a0 0x28408070000004080001028c03841 []
noncomputable def p120 := D 0x5050208304064d8e1 0x5c1d00002e10401000102208000071040003f802 [A p116,A p117,A p118,A p119]
noncomputable def cut125 := D 0x18c08181010a29722 0x41f8000001421fc3f867 [A p112,A p113,A p114,A p115,A p120]
noncomputable def p122 := D 0x1094060459836c63dc 0x112000040000102240500010a0003a042 []
noncomputable def p123 := D 0x15210e0459b8ed67da 0x14000490080002482280008a0280008a0100002288a000228050a2 []
noncomputable def p124 := D 0xa070604598266e25e 0xa218000001440000000a000028510a40e800048802 [A p122,A p123]
noncomputable def p125 := D 0x7830c04598266df1e 0xb80012200038800000214000a20e021403802 []
noncomputable def p126 := D 0x7830c045853085d9e 0x388000002340400011a0200b89110c0004307f []
noncomputable def p127 := D 0x9980a2c086063dd5f 0x401c0000003a0071220003f802 [A p125,A p126]
noncomputable def p128 := D 0x3181808b0a616a2 0x7e00001443002064000010320000c8000860041f80007e0fa0003e831 [A p124,A p127]
noncomputable def p129 := D 0x240a2c104064d8a1 0x40802 []
noncomputable def p130 := D 0x3181010b0a916e2 0x5c0107e0002140386f0000080007e [A p129]
noncomputable def p131 := D 0x385161820c0665c61 0x3e8000fc19c000320fc0003f0000fc19c3e801 []
noncomputable def cut136 := D 0x28b0208304180d5e3 0xce0003e87d0000003e8000fc19c0083140000400039 [A cut113,A p128,A p130,A cut125,A p131]
noncomputable def p133 := D 0xf0214c1328b9edc 0x2204381f0000005381f14c0004408703e000000a703e29804086 []
noncomputable def p134 := D 0x6a3cc13373625a 0x11607c450001400004581f114020000080380000e07b []
noncomputable def p135 := D 0x1a1e04c13286e05c 0x7c00000000114040080002303d0000f62243d085 [A p134]
noncomputable def p136 := D 0x133014086143da5f 0xe81a0000320fc0004300010c1a00007f0d00003407e [A p133,A p135]
noncomputable def cut141 := D 0x71418085304da20 0x1a0190320000000007400a1a0340000d00c83f066 [A p136]
noncomputable def p138 := D 0x70a1820c1465961 0x7d0001f8338660000001907e0fc1980007e0ce1983e801 []
noncomputable def p139 := D 0x50c08181010a1d7a2 0x19c330000fa1f4000000fa000338660020c400001 [A p138]
noncomputable def p140 := D 0x5020830418292e3 0x1f8000680fc1983307d0001f418839 [A cut93,A cut141,A p139]
noncomputable def p141 := D 0x481010b0a253e2 0x1508041b8000fc0003787e0fc19d1b837 []
noncomputable def p142 := D 0x1414104484d5a1 0x1a0340680001a000000000208190320000c81907e []
noncomputable def p143 := D 0xa0a0820c481d8a1 0x28000002080287e []
noncomputable def p144 := D 0xa2c10418912a3 0x400000040680001a0330000001a03f07e0cc0001907e0020c41b837 [A p141,A p142,A p143]
noncomputable def cut149 := D 0xc081810116151a4 0x106e14c0003906e0dc000a5 [A p140,A p144,A cut136]
noncomputable def p146 := D 0x6e103020214ea4 0xab0000041b85a0000040007e0fc0dc1b85a []
noncomputable def p147 := D 0x200410608dcd65 0x1b8aa0000dc2d0a9 [A p146]
noncomputable def p148 := D 0x2c8010904da5 0x210000040000b8020fc0dc0003715a000560a9 []
noncomputable def p149 := D 0x45280c80f347a09d 0x4000010020040000f22c43a00000e2c0010ae []
noncomputable def p150 := D 0x190021821f143d961 0x34017160000580ae0000085706700019c57800000000010ae0d01a033866 [A p149]
noncomputable def p151 := D 0x1f0818090160d324 0x3700019c578000002c0010ae0d01a0578660cc0003e8ad [A p150]
noncomputable def p152 := D 0xa2c4008606616e1 0x1c44300002e1b80b80000e1a93887100400001066 []
noncomputable def p153 := D 0xb0b2004106080d4e3 0x1a0338660fa1f4000000ce8040000206e0001b837 [A p152,A cut73]
noncomputable def p154 := D 0x40c0809016590a4 0xce1990080000a2180006606e000528000000dc1b8ad [A p153]
noncomputable def cut159 := D 0x818101202cd26 0x1640000003715a2b4000a9 [A p147,A p148,A p151,A p154,A cut149]
noncomputable def p156 := D 0x72c7c2268671c1f 0x362f40001b41df0000002f80b80002e0005e8bc0002f00b86a []
noncomputable def p157 := D 0x4a60820f85061dce0 0x18000040807000000050bc00e300600bf []
noncomputable def p158 := D 0x30a7c4044c25821 0x1f8000020fc0006000010201c5f867 [A p157]
noncomputable def p159 := D 0x3a60820f85064dd60 0xc80001717e304010320000c83f0000641f80007e []
noncomputable def p160 := D 0xa7c40418992a3 0x320000080000000e2fc010320fc004000670028b370000dc2984e [A p158,A p159]
noncomputable def cut165 := D 0x820301207cda6 0x5a000000028000ce2ec5d0001741685c8b8 [A p156,A p160]
noncomputable def p162 := D 0x468e10e0b27 0x5a0b20002d0000b41642c057 []
noncomputable def p163 := D 0x804012f08d66 0x2785d0000081b8000020dc2ea5a []
noncomputable def p164 := D 0x2e0410d1080ca7 0x2f8000020e00005e0020dc1b857 [A p163,A cut56]
noncomputable def p165 := D 0x1038682025cae8 0x2c85600015c0005c0b41602d856 [A p162,A p164,A cut49]
noncomputable def cut166 := D 0xd810d0c387eb 0x5b8001882dc618c3000000000c21722e4000a91702dc000b716c0005a8b4 [A p165,A cut159,A cut165]
noncomputable def cut167 := C (44,71,268435456,[13,19,43,61,71]) 0x2d45a0b3 [A cut166]
noncomputable def cut168 := C (40,257,35184372088832,[61,103,127,151,191,257]) 0 []
noncomputable def cut169 := C (40,383,2251799813685248,[43,61,103,127,151,191,383]) 0 []
noncomputable def cut170 := C (41,191,4398046511104,[43,61,103,113,127,191]) 0 []

end Checkpoints

theorem closed_44_71_0_268435456_13_19_43_61_71 : MathFleet.W114.Derives 44 71 0 268435456 {13,19,43,61,71} := by
  have hs : Valid 44 71 268435456 [13,19,43,61,71] := (A Checkpoints.cut167).proof
  have heq : ([13,19,43,61,71] : List ℕ).toFinset = ({13,19,43,61,71} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_40_257_0_35184372088832_61_103_127_151_191_257 : MathFleet.W114.Derives 40 257 0 35184372088832 {61,103,127,151,191,257} := by
  have hs : Valid 40 257 35184372088832 [61,103,127,151,191,257] := (A Checkpoints.cut168).proof
  have heq : ([61,103,127,151,191,257] : List ℕ).toFinset = ({61,103,127,151,191,257} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_40_383_0_2251799813685248_43_61_103_127_151_191_383 : MathFleet.W114.Derives 40 383 0 2251799813685248 {43,61,103,127,151,191,383} := by
  have hs : Valid 40 383 2251799813685248 [43,61,103,127,151,191,383] := (A Checkpoints.cut169).proof
  have heq : ([43,61,103,127,151,191,383] : List ℕ).toFinset = ({43,61,103,127,151,191,383} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

theorem closed_41_191_0_4398046511104_43_61_103_113_127_191 : MathFleet.W114.Derives 41 191 0 4398046511104 {43,61,103,113,127,191} := by
  have hs : Valid 41 191 4398046511104 [43,61,103,113,127,191] := (A Checkpoints.cut170).proof
  have heq : ([43,61,103,113,127,191] : List ℕ).toFinset = ({43,61,103,113,127,191} : Finset ℕ) := by decide
  rw [← heq]
  exact derive_of_valid (by decide) (by decide) hs

end MathFleet.W114.ZeroThree.Branch61Compact


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  change MathFleet.W114.HasWitness 45 61 2 33554432 {13,19,43,61}
  apply MathFleet.W114.derives_hasWitness
  exact MathFleet.W406.Direct61.fromZeroRows
    MathFleet.W114.ZeroThree.Branch61Compact.closed_40_257_0_35184372088832_61_103_127_151_191_257
    MathFleet.W114.ZeroThree.Branch61Compact.closed_40_383_0_2251799813685248_43_61_103_127_151_191_383
    MathFleet.W114.ZeroThree.Branch61Compact.closed_41_191_0_4398046511104_43_61_103_113_127_191
    MathFleet.W114.ZeroThree.Branch61Compact.closed_44_71_0_268435456_13_19_43_61_71
