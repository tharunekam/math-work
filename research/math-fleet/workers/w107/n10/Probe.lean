import Mathlib

/-!
The ten-index case with all supports of size two or three. Each of the 1,681
rows colors a complete triple packing with all its permissible pairs, and
the 17,702 transitions account for every legal triple addition. The kernel
checks the color classes and relabelings before applying catalog induction.
The semantic catalog and bit-mask operations adapt the upstream order-below-ten
proof credited to @zarnab222-dev, Git blob f7428b0ba199759153337c70be09987be14cab84.
-/

-- The semantic catalog and checked bit-mask operations adapt the upstream
-- fewer-than-ten-cliques certificate by @zarnab222-dev. This specialization
-- certifies extensions by triples only and concludes a support-family coloring.
open Finset

namespace E19TenCatalog

/-- A state admits its large supports and all pairs compatible with them. -/
def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

/-- Following one transition per large support reaches a relabeling of the entire family. -/
theorem reaches_large_family {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), B.card = 3 → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n)))
    (large : ∀ B ∈ J, B.card = 3)
    (linear : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = J.image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨i, hi⟩ := initial
    exact ⟨i, Equiv.refl _, by simpa using hi⟩
  | @insert B J hBJ ih =>
    have sub : J ⊆ insert B J := Finset.subset_insert _ _
    obtain ⟨i,e,hi⟩ := ih (fun U hU => large U (sub hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have sizeB : (B.map e.toEmbedding).card = 3 := by
      simpa using large B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      exact linear B (Finset.mem_insert_self ..) V (sub hV) (fun h => hBJ (h ▸ hV))
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- Certified coverage and proper colorings of the catalog states imply a proper coloring
of all intersecting supports in every linear family of pairs and triples. -/
theorem color_of_catalog {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), B.card = 3 → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ 3)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let J := H.filter (fun A => 3 ≤ A.card)
  obtain ⟨i,e,hi⟩ := reaches_large_family states initial step J
    (fun B hB => Nat.le_antisymm (size B (Finset.mem_filter.mp hB).1).2 (Finset.mem_filter.mp hB).2)
    (fun A hA B hB => linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := (size _ A.property).1
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19TenCatalog

open Finset
namespace E19TenMask

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j,hj,e⟩ => (Fin.ext e : j = i) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem encode_lt {n : ℕ} (A : Finset (Fin n)) : encode A < 2^n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode,testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_decode {n mask : ℕ} (lt : mask < 2^n) : encode (decode n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  by_cases hj : j < n
  · constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hb
      exact ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))
    rw [h]
    simp only [Bool.false_eq_true,iff_false,not_exists]
    rintro i ⟨hi,he⟩
    have := i.isLt
    omega

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,testBit_encode_nat,testBit_encode_nat,testBit_encode_nat]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,(mem_inter.mp hi).1,e⟩,⟨i,(mem_inter.mp hi).2,e⟩⟩
  · rintro ⟨⟨i,hi,e⟩,⟨k,hk,f⟩⟩
    have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i,mem_inter.mpr ⟨hi,eq ▸ hk⟩,e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_encode_nat,mem_image]
  have h := congrArg Finset.card eq
  simpa only [count,List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero,encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq,encode_eq_zero,nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter,encode_nonzero_iff]

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i,j} = 2^i.val ||| 2^j.val := by
  simp [encode,fold_insert,hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2^i.val ||| 2^j.val := by
  constructor
  · intro h
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo|hi
    · exact ⟨i,j,lo,encode_pair i j hn⟩
    · exact ⟨j,i,hi,(encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i,j,lo,e⟩
    have eq : A = {i,j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq,card_pair lo.ne]

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode,fold_map,permute,decode_encode]
  apply fold_congr
  intro i hi
  simp [hp]

end E19TenMask

open Finset
namespace E19TenMask

def permuteFast (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k+1 =>
    let lower := permuteFast k pos m
    if m.testBit k then lower ||| (1 <<< pos k) else lower

private theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
    (permuteFast n pos m).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ pos i = j := by
  induction n with
  | zero => simp [permuteFast]
  | succ k ih =>
    rw [permuteFast]
    by_cases h : m.testBit k = true
    · simp only [if_pos h,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
        Nat.testBit_two_pow,decide_eq_true_eq,ih]
      constructor
      · rintro (⟨i,hi,h1,h2⟩|hk)
        · exact ⟨i,by omega,h1,h2⟩
        · exact ⟨k,by omega,h,hk⟩
      · rintro ⟨i,hi,h1,h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact Or.inl ⟨i,hi,h1,h2⟩
        · exact Or.inr h2
    · rw [if_neg h,ih]
      constructor
      · rintro ⟨i,hi,h1,h2⟩
        exact ⟨i,by omega,h1,h2⟩
      · rintro ⟨i,hi,h1,h2⟩
        have ne : i ≠ k := fun eq => h (eq ▸ h1)
        exact ⟨i,by omega,h1,h2⟩

theorem permuteFast_eq (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) :
    permuteFast n pos m = permute n pos m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have bits (A : Finset (Fin n)) :
      (A.fold (fun a b : ℕ => a ||| b) 0 (fun i : Fin n => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
      simp
  rw [testFast,permute,bits]
  constructor
  · rintro ⟨i,hi,h1,h2⟩
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩
  · rintro ⟨i,hi,h2⟩
    exact ⟨i.val,i.isLt,(mem_filter.mp hi).2,h2⟩

def clear (m : ℕ) : ℕ := m &&& (m-1)

theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count,clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count,clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m-1) := by
        change 2*m-1 = 2*(m-1)+1
        omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by
        simp only [clear,pred,Nat.land_bit,Bool.false_and]
      simpa only [eq,count,Nat.bitIndices_bit_false,List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by
        change 2*m+1-1 = 2*m
        omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by
        simp only [clear,pred,Nat.land_bit,Bool.true_and,Nat.and_self]
      rw [eq]
      simp only [count,Nat.bitIndices_bit_true,Nat.bitIndices_bit_false,List.length_cons,
        List.length_map,Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty,List.map_nil,List.sum_nil] using s.symm
  · rintro rfl
    simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← count_zero_iff,count_clear]
  omega

end E19TenMask

namespace E19TenCert

structure Row where
  blocks : List Nat
  groups : List (List Nat)
  extensions : List (Nat × Nat × Nat)
deriving Inhabited

def state (n : ℕ) (row : Row) : Finset (Finset (Fin n)) :=
  row.blocks.toFinset.image (E19TenMask.decode n)

def bounded (n : ℕ) (row : Row) : Bool := row.blocks.all (· < 2^n)

def pos (w i : ℕ) : ℕ := (w >>> (4*i)) % 16

def permOK (n w : ℕ) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => E19TenMask.count (b &&& u) ≤ 1)

def tripleMasks (n : ℕ) : List Nat :=
  (List.range (2^n)).filter (fun b => decide (E19TenMask.count b = 3))

def candidates (n : ℕ) (row : Row) : List Nat :=
  (tripleMasks n).filter (fits row.blocks)

def entryOK (n : ℕ) (rows : Array Row) (row : Row) (t : Nat × Nat × Nat) : Bool :=
  let (b,j,w) := t
  match rows[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19TenMask.permute n (pos w))
    permOK n w && mapped.all dst.blocks.contains && dst.blocks.all mapped.contains

def transitionsOK (n : ℕ) (rows : Array Row) (row : Row) : Bool :=
  row.extensions.map Prod.fst == candidates n row && row.extensions.all (entryOK n rows row)

end E19TenCert

open Finset

namespace E19TenCert

def colorOK (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := 2^i ||| 2^j
      !(fits row.blocks pair) || assigned pair)

theorem row_colored {n : ℕ} (hn : 0 < n) (row : Row) (hb : bounded n row = true)
    (hc : colorOK n row = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, E19TenCatalog.eligible (state n row) A →
      E19TenCatalog.eligible (state n row) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨size,clean⟩,blocks⟩,pairs⟩ := hc
  have bound : ∀ u ∈ row.blocks, u < 2^n := by
    simpa only [bounded,List.all_eq_true,decide_eq_true_eq] using hb
  have covered (A : Finset (Fin n)) (hA : E19TenCatalog.eligible (state n row) A) :
      ∃ g ∈ row.groups, E19TenMask.encode A ∈ g := by
    have casted : (row.groups.any fun g => g.contains (E19TenMask.encode A)) = true := by
      rcases hA with big | ⟨hpair,linear⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp big
        have inList := List.mem_toFinset.mp hu
        rw [E19TenMask.encode_decode (bound u inList)]
        exact blocks u inList
      · obtain ⟨i,j,lt,eq⟩ := (E19TenMask.pair_mask_iff A).mp hpair
        have fit : fits row.blocks (E19TenMask.encode A) = true := by
          simp only [fits,List.all_eq_true,decide_eq_true_eq]
          intro u hu
          have member : E19TenMask.decode n u ∈ state n row :=
            mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have cap := linear _ member
          rw [← E19TenMask.count_encode, E19TenMask.encode_inter, E19TenMask.encode_decode (bound u hu)] at cap
          exact cap
        have checked := pairs j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr lt)
        rw [← eq,fit] at checked
        simpa using checked
    simpa only [List.any_eq_true,List.contains_iff_mem] using casted
  let atColor (A : Finset (Fin n)) (i : Fin n) :=
    ∃ h : i.val < row.groups.length, E19TenMask.encode A ∈ row.groups[i.val]'h
  have colorExists (A) (hA : E19TenCatalog.eligible (state n row) A) : ∃ i, atColor A i := by
    obtain ⟨g,hg,ha⟩ := covered A hA
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨j,hj.trans_le size⟩,hj,eq ▸ ha⟩
  let c (A : Finset (Fin n)) : Fin n :=
    if h : E19TenCatalog.eligible (state n row) A then (colorExists A h).choose else ⟨0,hn⟩
  have assigned (A) (h : E19TenCatalog.eligible (state n row) A) : atColor A (c A) := by
    simpa only [c,dif_pos h] using (colorExists A h).choose_spec
  refine ⟨c,?_⟩
  intro A B a b ne meet eq
  obtain ⟨ha,haMem⟩ := assigned A a
  have bh : atColor B (c A) := eq ▸ assigned B b
  obtain ⟨_,hbMem⟩ := bh
  have pair := clean _ (List.getElem_mem ha) _ haMem _ hbMem
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at pair
  exact pair.elim (fun h => ne (E19TenMask.encode_injective h)) ((E19TenMask.inter_nonzero_iff A B).mpr meet)

end E19TenCert

open Finset
namespace E19TenCert

private theorem witness_equiv {n w : ℕ} (ok : permOK n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  simp only [permOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  let f (i : Fin n) : Fin n := ⟨pos w i.val,(ok _ i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq : pos w i.val = pos w j.val := congrArg Fin.val he
    exact Fin.ext (((ok _ i.isLt).2 _ j.isLt).resolve_right (fun h => h eq))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), fun _ => rfl⟩

private theorem row_step {n : ℕ} (rows : Array Row) (i : Fin rows.size)
    (hb : bounded n rows[i] = true) (ok : transitionsOK n rows rows[i] = true)
    (B : Finset (Fin n)) (large : B.card = 3)
    (linear : ∀ U ∈ state n rows[i], (B ∩ U).card ≤ 1) :
    ∃ (j : Fin rows.size) (e : Fin n ≃ Fin n),
      state n rows[j] = (insert B (state n rows[i])).image (Finset.map e.toEmbedding) := by
  classical
  let row := rows[i]
  have boundedB (u) (hu : u ∈ row.blocks) : u < 2^n := by
    exact of_decide_eq_true (List.all_eq_true.mp hb u hu)
  have fitsB : fits row.blocks (E19TenMask.encode B) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    have member : E19TenMask.decode n u ∈ state n row :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have cards := linear _ member
    rw [← E19TenMask.count_encode, E19TenMask.encode_inter, E19TenMask.encode_decode (boundedB u hu)] at cards
    exact decide_eq_true cards
  have cand : E19TenMask.encode B ∈ candidates n row := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (E19TenMask.encode_lt B), ?_⟩, fitsB⟩
    exact decide_eq_true (by simpa only [E19TenMask.count_encode] using large)
  obtain ⟨entries,valid⟩ := Bool.and_eq_true_iff.mp ok
  change (row.extensions.map Prod.fst == candidates n row) = true at entries
  rw [← beq_iff_eq.mp entries] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19TenMask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  change entryOK n rows row (E19TenMask.encode B,j,w) = true at check
  dsimp only [entryOK] at check
  split at check
  · contradiction
  · rename_i dst hd
    obtain ⟨hj,hdst⟩ := Array.getElem?_eq_some_iff.mp hd
    let idx : Fin rows.size := ⟨j,hj⟩
    have di : rows[idx] = dst := hdst
    obtain ⟨a,backward⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨pw,forward⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨e,hpos⟩ := witness_equiv pw
    refine ⟨idx,e,?_⟩
    rw [di]
    have decoder (u : ℕ) (hu : u ∈ E19TenMask.encode B :: row.blocks) :
        E19TenMask.decode n (E19TenMask.permute n (pos w) u) = (E19TenMask.decode n u).map e.toEmbedding := by
      have hlt : u < 2^n := (List.mem_cons.mp hu).elim
        (fun h => h ▸ E19TenMask.encode_lt B) (boundedB u)
      have eq := E19TenMask.encode_map (E19TenMask.decode n u) e (pos w) hpos
      rw [E19TenMask.encode_decode hlt] at eq
      rw [← eq,E19TenMask.decode_encode]
    have seteq : insert B (state n row) =
        (E19TenMask.encode B :: row.blocks).toFinset.image (E19TenMask.decode n) := by
      simp [state,E19TenMask.decode_encode]
    change state n dst = (insert B (state n row)).image (Finset.map e.toEmbedding)
    rw [seteq]
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      have hm' := List.contains_iff_mem.mp (List.all_eq_true.mp backward m (List.mem_toFinset.mp hm))
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm'
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := List.contains_iff_mem.mp
        (List.all_eq_true.mp forward _ (List.mem_map_of_mem hu'))
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

end E19TenCert

namespace E19TenCert

def quickFits (blocks : List ℕ) (b : ℕ) : Bool :=
  blocks.all (fun u => E19TenMask.clear (b &&& u) == 0)

/-- The 120 triple masks at order ten, shared by every row. -/
def tenTriples : List Nat :=
  [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37,
    38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73,
    74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 131,
    133, 134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164,
    168, 176, 193, 194, 196, 200, 208, 224, 259, 261, 262, 265,
    266, 268, 273, 274, 276, 280, 289, 290, 292, 296, 304, 321,
    322, 324, 328, 336, 352, 385, 386, 388, 392, 400, 416, 448,
    515, 517, 518, 521, 522, 524, 529, 530, 532, 536, 545, 546,
    548, 552, 560, 577, 578, 580, 584, 592, 608, 641, 642, 644,
    648, 656, 672, 704, 769, 770, 772, 776, 784, 800, 832, 896]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem tenTriples_eq : tenTriples = tripleMasks 10 := by decide +kernel

def quickTripleMasks (n : ℕ) : List Nat :=
  if n = 10 then tenTriples else tripleMasks n

private theorem quickTripleMasks_eq (n : ℕ) : quickTripleMasks n = tripleMasks n := by
  by_cases h : n = 10
  · subst n
    simpa only [quickTripleMasks, if_pos rfl] using tenTriples_eq
  · simp only [quickTripleMasks, if_neg h]

def quickCandidates (n : ℕ) (row : Row) : List ℕ :=
  (quickTripleMasks n).filter (quickFits row.blocks)

def quickEntry (n : ℕ) (blocks : Array (List ℕ)) (row : Row) (t : ℕ × ℕ × ℕ) : Bool :=
  let (b,j,w) := t
  match blocks[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19TenMask.permuteFast n (pos w))
    permOK n w && mapped.all dst.contains && dst.all mapped.contains

def quickColor (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := (1 <<< i) ||| (1 <<< j)
      !(quickFits row.blocks pair) || assigned pair)

def quick (n : ℕ) (blocks : Array (List ℕ)) (row : Row) : Bool :=
  let bound := row.blocks.all (· < (1 <<< n))
  let transitions := row.extensions.map Prod.fst == quickCandidates n row &&
    row.extensions.all (quickEntry n blocks row)
  (bound && transitions) && quickColor n row

private theorem quickFits_eq (blocks : List ℕ) (b : ℕ) : quickFits blocks b = fits blocks b := by
  simp only [quickFits,fits,E19TenMask.clear_zero_test]

private theorem quickCandidates_eq (n : ℕ) (row : Row) : quickCandidates n row = candidates n row := by
  simp only [quickCandidates,candidates,quickTripleMasks_eq,quickFits_eq]

private theorem quickEntry_eq (n : ℕ) (rows : Array Row) (row : Row) (t : ℕ × ℕ × ℕ) :
    quickEntry n (rows.map Row.blocks) row t = entryOK n rows row t := by
  rcases t with ⟨b,j,w⟩
  have perm : E19TenMask.permuteFast n (pos w) = E19TenMask.permute n (pos w) :=
    funext (E19TenMask.permuteFast_eq n (pos w))
  simp only [quickEntry,entryOK,Array.getElem?_map]
  cases h : rows[j]? <;> simp only [Option.map_none,Option.map_some,perm]

private theorem quickColor_eq (n : ℕ) (row : Row) : quickColor n row = colorOK n row := by
  simp only [quickColor,colorOK,quickFits_eq,Nat.shiftLeft_eq,one_mul]

theorem quick_eq (n : ℕ) (rows : Array Row) (blocks : Array (List ℕ)) (row : Row)
    (h : blocks = rows.map Row.blocks) :
    quick n blocks row = ((bounded n row && transitionsOK n rows row) && colorOK n row) := by
  subst blocks
  have agree : quickEntry n (rows.map Row.blocks) row = entryOK n rows row :=
    funext (quickEntry_eq n rows row)
  simp only [quick,bounded,transitionsOK,quickCandidates_eq,agree,quickColor_eq,Nat.shiftLeft_eq,one_mul]

end E19TenCert

namespace E19TenCert

def certified (n : ℕ) (rows : Array Row) : Bool :=
  rows.all (fun row => bounded n row && transitionsOK n rows row && colorOK n row)

theorem certified_of_quick (n : ℕ) (rows : Array Row) (blocks : Array (List ℕ))
    (project : blocks = rows.map Row.blocks) (quick_checked : rows.all (quick n blocks) = true) :
    certified n rows = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  exact (quick_eq n rows blocks rows[i] project) ▸ (Array.all_eq_true.mp quick_checked i hi)

theorem solve {n : ℕ} (hn : 0 < n) (rows : Array Row)
    (i0 : Fin rows.size) (h0 : rows[i0].blocks = []) (checks : certified n rows = true)
    (H : Finset (Finset (Fin n))) (small : ∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ 3)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have good (i : Fin rows.size) := Array.all_eq_true.mp checks i.val i.isLt
  simp only [Bool.and_eq_true] at good
  apply E19TenCatalog.color_of_catalog (fun i : Fin rows.size => state n rows[i]) _ _ _ H small linear
  · refine ⟨i0, ?_⟩
    change rows[i0].blocks.toFinset.image (E19TenMask.decode n) = ∅
    rw [h0]
    simp
  · intro i
    exact row_step rows i (good i).1.1 (good i).1.2
  · intro i
    exact row_colored hn rows[i] (good i).1.1 (good i).2

end E19TenCert

namespace E19TenData

open E19TenCert

private def p0 : Array Nat := #[654820258320,590395748880,590143107585,650793726480,645729042960,650758214160,654804468240,650793587760,590394765825,654567617025,654820119600,654784746000,582342685200,645728904240,654749094960,650757936720,654768955920,650742424080,650777936400,650722563120,654784468560,645713175600,452455514640,590377009665,590345429505,646514345265,453204452355,641702433600,650722424400,521944568880,590395610160,654819275265,654804390720,521908917840,641595896640,654804529680,654532806465,654804329280,654749033280,654787695105,650722501440,645729104160,646480085505,628966557795,641615819280,654804468000,645641934960,453206557185,641595558000,627475633200,641615403120,641631547680,645458768385,645622428480,453206214465,590379881520,636586370640,383435108610,581051830785,582323945985,654565512195,521944707600,637386904065,578028701505]

private def p1 : Array Nat := #[641686782240,654748956240,654820196880,636602438160,641580168240,654520308225,654748894560,654804390960,582341702145,589049116500,627424330560,176504067120,582292365825,590108639745,590141002755,632524187760,645622089840,645658079520,650777936160,452455576080,580950034785,590379819840,632524603920,654565442835,576220841235,590108297025,646479742785,654820196640,582342546480,645606422640,654486623235,521873544240,521909195280,578029044225,590394557745,650742423840,654768739680,169273807875,452450256660,580442409315,581586727425,590140933395,627475571760,636586648080,653495718915,521873405520,560309750115,568848900945,581584622595,632559838560,646477980675,650192704515,650742207840,178263426915,448643285505,453240816945,577558021395,577975433025,590380020240,645723784980,447371822355,623397798960,636586370400,641686843680]

private def p2 : Array Nat := #[645728904000,645728965440,650722362720,580361984355,590379958560,627440059200,641702572320,654567494145,436349448720,516016916790,521438303235,560291993955,572146067265,582306895440,629234992995,641702511120,649217528835,654565511235,178264409940,451328227335,521893466640,568870439265,578063303985,580514829315,582270276705,590323340385,590363185665,627459843120,627459904320,628526441220,629331612720,641631486240,645411243825,646426474305,314479890960,517882386000,521928917520,580379740515,581518362945,582271521840,627459704400,629336703315,641679762180,650287322115,654768955680,654804329520,654820258080,423139232115,452137715505,452184901425,452187206145,491840952675,521925968385,576687009825,580928496465,582270346065,582310036305,590324585520,623413527600,627475632960,636479833440,636602099280,637590331905,645642350880]

private def p3 : Array Nat := #[645729104400,650777858880,156818082165,434488046340,446749096215,449212318995,521944645920,558420628305,559520772885,582271383120,582292210785,590095713105,590323409745,628967540820,629336527875,632777245185,636550780800,642201487170,650742146400,650758213920,650777797680,650793664800,654486868035,654820119360,144256238640,164710413060,176488276800,178360046640,435025293825,449212388355,453242008080,576601799025,577491831105,590095590225,590359959120,636551135520,636551196960,640896996930,641702510880,645642351120,645658018080,645706294020,650742146640,654567408465,654769017120,654784406880,654819067185,144291750720,161218654980,165441194355,178364961795,178365137235,418113651315,436349448480,452936082435,517847012400,520251181140,521893127760,550380009105,564104538465,568848505185,576189383955,580424653155,581586519345]

private def p4 : Array Nat := #[582270469425,582326895120,588969674595,590323533105,590345274465,632841203730,637323577425,641579890800,649161885795,650742485520,650743407105,650774987265,653473625940,654769938945,172879221525,176488199760,177822775380,384503449410,418021276035,418021737075,436346160945,448172066580,448174032690,449126548785,451600806660,452138054145,452186998065,453238850835,453238920195,516623111685,520329640020,521893189200,580514759955,581584553235,582326894880,590376608865,623397521280,627424114800,629235976020,632453363040,632539916400,632560116000,641631070320,646448627745,646514552865,653490803760,654520099665,654568600080,654754010115,654768678480,654784745760,654804529440,169273983315,173835113475,176503928400,177460380420,177994991715,178261460805,178326095475,290304909600,383913498660,436057868580,436278424080,436346499585]

private def p5 : Array Nat := #[447340365075,452452288305,453210550800,517846873680,521894388225,560229325155,568870920705,577975567665,580995588885,581507752785,582326756160,582341494065,628240184085,632453162880,632844337170,636566864160,636586647840,637407547905,640863443010,640896418050,641615819040,641697518340,645374963745,645460734465,650721387345,650742208080,653493560085,653495963715,654281082690,654733304880,156786849285,164685236535,169258254675,173251063860,174221104965,176488338480,177993025605,177995277315,178263647235,246223874055,306707437650,315738182160,422383274295,422945558595,431731864065,431946757425,448598724675,452137808130,452452626945,453207263025,453207601665,517866873120,517918037040,520248232005,520278337620,521893466400,560247081315,560765212500,564057352545,568633338225,572146066545,572193252465,576219190275,576686401905]

private def p6 : Array Nat := #[582271460160,582291382800,589048133445,623362070400,623397860400,629336772675,632540394000,636479694720,636479694960,636566925600,637323989505,637860729360,640830015105,641579890560,641580106800,645411336225,645458522145,645729042720,646514553345,646515536400,650706634080,650706773040,650742485280,650757875040,650777797440,653492507670,653495649555,653495894355,654029771280,654295851780,654296097540,654501507105,654520222545,654754254915,654799028835,654801519105,144220649040,156867465525,173030848005,173494857795,176452764480,176504005440,178265674800,290213885520,314464100640,314479613520,315201030225,315263944785,315463575045,371633359140,379088965650,382898107140,422929584195,426682970130,434219676675,448711176705,449179682625,452132892705,452184774450,453241024545,453241025025,491858708835,516087108630,516354802710]

private def p7 : Array Nat := #[520367465220,521928978720,550348551825,568549012785,571886440500,572141309985,576181588020,576757703985,580779312150,582310121985,589071209475,590055163185,590141001795,590363099985,623397582720,627424053360,627475571520,628794341460,629237240880,637621249665,641631070080,645376868385,645606422400,645724050180,646260789315,646484079120,649099216995,649485115650,649722864945,650287251795,654217515060,654479537985,654787694625,36093178905,109021841415,161171386740,165247520835,165441671235,168721146645,172878928245,172973300085,172999336245,173528058195,173536514115,177460152420,177554875140,177576808500,177995974740,178347512835,178365206595,290198095200,314463823200,314463884880,315786228225,315801096720,369672784200,371901794340,379618666260,384523518240,413728847895,422316705555,429519311475,432000233505,432004989810]

private def p8 : Array Nat := #[434203805475,435009565185,435018007335,436094841090,448589808945,449177716515,452171269425,452185240065,452987192595,453141086835,453153080625,490843693365,492092614740,492180803685,500415465765,516090250515,516623303445,520632931590,521893127520,521909195040,550366582065,558504424545,559578218805,559798120500,567631282965,568968217365,568972235265,572193718530,577409029395,577438827825,580928100705,581507961345,582309913905,582342623520,588952901430,589055411475,589070164740,590142899025,590324446800,623449039680,627475494240,628431946500,628549357620,629319078915,632468891520,632575906080,637135184130,637323804930,637908775425,640327775235,640596144900,641161654290,641615341440,641631131760,642221556000,645376517505,645411336450,645411582465,645458429745,645629228820,645641873280,645657602160,645657663600,645725751090]

private def p9 : Array Nat := #[645725816625,646260720915,646467366945,646480791345,646481129985,649144129635,649214317590,649670494290,650287076355,650757875280,650777997840,650793526080,650793665040,653376427875,653394184035,653495717955,653495964675,653966856720,654486622275,654531719235,654533149185,654565266435,654567408945,654754009155,654754255875,654768678240,654768739920,654769017360,654769783905,654784407120,654787609425,654787817505,654820057920,91842234375,95114692920,95986792455,152003152215,156518417925,156893384805,157135896885,160575357300,161448624180,164694602100,165155538195,168729532470,168736929285,172222646070,173414118675,173528404020,173567726595,173762693475,174218155860,174221378325,177728750340,177846161475,178349477955,225860616480,229670141970,246293730930,285667325445,289532117250,290320699920,302851387905,303097676625]

private def p10 : Array Nat := #[311269987845,315269186385,315284915025,349540190535,370330835010,371670331650,373685523000,374607976770,383166515010,383383929090,383983829250,417995164035,417995523075,418113549315,419116352055,426702815250,431914170450,431914965105,431915087985,434102339955,434755344450,434986647585,436349309760,436349310000,442803519540,443062174035,443062243395,444563277105,448095547410,448642812225,449159960355,449160094995,451374563895,452102989185,452103340290,452132350065,452137591665,452439647280,452455375920,452987260995,453152945985,490843746405,492143917140,516017899875,517831083360,517918114080,521872299105,521893188960,521908856400,521928778560,521928917280,521941619715,521944646160,558456141105,559278014550,559546392885,559796031540,560083324995,560115028035,560310345795,560846620515,563985487425,563985605745,564057772065]

private def p11 : Array Nat := #[568700442450,572038669425,572162844225,576753979410,577460539425,577975382865,580380723540,580459182420,580511618070,581047812885,581474206035,581474276355,581487071265,581584376835,582238889265,582242013750,582258786915,582307172880,582342484800,590055028545,590311850595,590323463745,623362009200,623413249920,623413250160,627424114560,627424392000,627459765840,627459842880,627459904560,628280918325,628431718500,628700316420,628817727555,629045016645,632453301600,632469091920,632540332320,636479894880,636602376480,637055435010,637386491985,637590898770,637923643920,640627970820,641133146370,641702372160,645406421025,645460526385,645629677620,645662994465,645724049460,645726155265,646477776675,650192879955,650777997600,653396431920,654280165140,654533855025,654534193665,654537142800,654816923715,654819151905,26666420265]

private def p12 : Array Nat := #[35256354345,36091089945,104541129060,143235965700,144220587600,151942940055,156786255765,161180192820,164107419975,164710780980,167878689540,167931958080,168737243445,169718931795,169942911060,172973716245,173031162165,173502722115,173745463635,173787857235,173830198320,176452487280,178073450565,178347144195,178360045635,178360046595,178364960835,178364961840,178365207555,178365207600,210522969960,211532552310,224839360770,225773447040,227760228390,241676265750,245087355510,279983593350,285635743845,290197956720,290213824080,290285187600,303097738545,305639326485,306690660690,307142141445,309933053445,311168673285,314463823440,314479829280,314479890465,314479890945,315230810130,315285000705,315738181665,315738182145,343924040850,344423819655,348001875090,356790866040,358362990690,358915532610,363210176130,369427485735]

private def p13 : Array Nat := #[369925556535,369928374660,371532056370,371858829570,378919782210,379688388930,382813275780,383938425090,384454582530,384523579680,384523579920,413191985175,413412788115,418109719095,421738349895,422253631875,422392639860,423058807155,425358272535,429519219075,429519245955,431946695985,433951351575,434064795795,434127403395,434127864435,434219778675,434219983620,434923121025,435000251175,436091384580,436262279280,436278362400,436283122545,436283338785,436326303780,443062174995,443077902675,443077972035,447217997715,447906584370,448611520545,448710968625,449126414145,452137807905,452165903745,452184777585,452184993825,453186492195,453210489120,486178852950,490835883525,491778283875,491824179540,494345397510,503474307330,507486684435,509361795600,515955231075,516891543060,517162217985,517845767265,517882663440,520366405125]

private def p14 : Array Nat := #[520368685395,521369298195,521441391120,521893404960,521908856160,521944707360,550599226905,555546534660,558472967265,558473036625,558504493905,559712242020,560074864980,560275220820,560276203845,560325540165,560326523220,560845637430,560846620275,562914693750,564104957970,564110180370,566977007955,568633946145,568915993365,568972149585,576452923410,576758034465,576910800660,577447743555,577945817715,577975567185,578009113875,578016202785,578026735395,580361001300,580995193125,581587710480,588951918435,588953884485,589069050645,589855655700,589856573250,590062289235,590294955030,590308795200,590324523840,590344168800,590362977585,590379881280,590395548480,590395609920,590395687200,590395748640,620423951640,623362147680,623377737600,623397521520,623448900960,623616788550,624153593475,627388679520,627388740960,627424053120]

private def p15 : Array Nat := #[627475433040,627475494480,629297661555,629318710275,629331611715,629331612675,629336526915,629336527920,629336773635,629336773680,632453163120,632453224320,632468953200,632575567440,636333982485,636550719360,636550719600,636566448000,636584743170,636602099040,636602437665,636602438145,637854492165,637860728865,637860729345,640338118275,640359539460,640627971075,640864776705,641595896880,641615341680,641615757600,641631547920,641931085860,642199521060,642221617440,642221617680,644649858420,644923540755,645411119985,645439782945,645622428720,645629677635,645641873520,645657601920,645658079760,645705924660,645723600660,646209610755,646426424145,646448443905,646484017440,648850854720,648914567940,649178658900,649186001235,649217773635,649481950470,649924272900,650721317985,650793726240,653477901315,653490802755,653490803715]

private def p16 : Array Nat := #[653495718960,653495964720,653731567170,653763305730,654009901845,654014902785,654032720385,654301151520,654301213200,654533947425,654537081120,654736360035,654749093955,654749094915,654754010160,654754255920,654801118305,654817170435,654819274785,9803609625,13531956615,26613389655,27181286295,30425752425,35739891225,78249220455,78272288775,82225698630,82683916950,82835560200,86747215110,86861047560,87395694120,90247042920,90314081385,91276588695,91855726980,91855882020,91960260615,95868766215,108836096100,137766520185,137845110345,138385037655,138401814615,142666399830,142699087110,143235680100,143703708420,143756976960,144291812400,150598076790,150598154310,150676797510,150693251445,156504365445,156549277845,156599064885,156599157525,156817713045,159341872755,161163000180,161353840260,161354024580]

private def p17 : Array Nat := #[164694603540,165110449155,165173301315,165360768915,168637333605,168713128245,168730046550,169199833155,169673843715,169718405475,169806790965,169939961925,170004596835,170060239875,172878804885,173208073875,173243199540,173299294980,173527808340,173536268355,173700024675,173701007700,173704307520,173729147205,173763289155,174300028995,174338429955,176488138080,176503866720,177173116950,177577591140,177845916675,177993172485,177996321540,178326091380,178326499380,208462234215,211125097575,211569412470,211611191670,211645190760,212409012870,214769883495,215101229430,215101306950,216379983255,224839927650,225789237360,227777004135,227785851510,227792732775,227975702535,229261280370,229890856050,229938327570,230050646130,233291550855,233345483010,233430085890,240611648535,245977130880,245977131120,246012781920,246223995495]

private def p18 : Array Nat := #[275723524185,280020742230,283519838295,285448176405,285498955830,285716607765,288158285910,288187639815,288189743190,288189907590,289748386050,289801654560,290320699425,290320699905,297980756850,300806125605,300924899895,302048182290,302048182305,302149496865,303097738065,303119757345,305500033125,305531490405,305623281765,307141937445,307191028005,309781303605,309901471845,314121259125,314170349655,314462195970,315201442305,315263817810,315264356865,315731944965,315786473985,315801096225,315801096705,315804045345,315804045825,315804168225,343924827945,343926072360,344562475335,349637327175,349924505220,350359152420,352345145655,353102758215,353802221715,356639670855,356641825095,358516529250,358739874930,358740160530,358915409730,369521857575,369686577780,369769986375,369795474180,370063905540,370331944050,370332352770]

private def p19 : Array Nat := #[370600784385,373685430600,378872596290,379625705490,380374312770,380390225730,380429670210,380476917570,383165405250,383197972290,383981389860,384450369060,384456202050,384470311170,384521429010,384523518480,413413246755,413475698835,413697317175,414233991480,416705446695,417771786360,422299926900,422383792455,425556480120,426666135570,429640472355,429656265015,429656449815,430991475495,433946367015,434064889635,434097293640,434194956855,434219675700,434219714340,434352884100,434488414980,434750363655,434756677890,434756862210,434916370455,435024955185,435025047810,436015731570,436092536595,436092736515,436211294580,436242772800,436262217600,436278424065,436342104855,436346037105,436346253345,436349248320,436349248560,436349387040,442941145155,443003998275,444533478675,446833107735,447306887235,447369971475,447637450770]

private def p20 : Array Nat := #[447909016065,449133429075,449133498435,449167183905,449180024865,451374363975,452100892785,452136763650,452355700500,452389249905,452389466145,452448232215,452450072340,452452164465,452452380705,452455575840,452892889155,453203206935,453204248355,453206213745,453207139185,453207355425,486558676230,486809815395,490591289670,490843869285,490859422005,490859790645,491077603380,491396530515,491875481940,492093597765,492179820630,492183031875,494266384470,494613829125,495373522050,496225027170,498258483555,498773561445,498778268565,498897126165,498907747845,498912854805,499964189010,500383780965,500464556325,504709388580,506960614440,508036126770,509358707715,509361656880,515936491860,515937474915,515954247990,515983370580,516001126710,517049942355,517083243345,517160042835,517162009905,517816345875,517817381910,517882324320]

private def p21 : Array Nat := #[517885526865,517917975360,519997556790,520234408005,520311883830,520365298710,520366351125,520367388180,520816560165,521034491970,521106849810,521441252400,521873344080,521893405200,521894233185,521908917600,521912058705,521923478115,521928840000,521944507200,550348879425,550367565105,550870881555,555503525955,558419491185,558420539745,558450825585,558467814225,558504302145,559712307555,559807030020,559807030275,559814893620,559815200820,560334983235,560382345555,560382414915,560783951715,560885731395,563985422145,564104957985,568821190965,569471340645,571656839940,571925271555,572158021665,572163244065,575648445465,575648567865,575648572185,576221155395,576726454305,577438562625,577481221425,577491996705,579925779225,580362967350,580363950405,580425179475,580458199365,580459432275,580467573075,580467642435,580515004755]

private def p22 : Array Nat := #[580515074115,580937343285,580998142290,581051745105,581219391810,581465359665,581474275395,581474451795,581508083745,581584552275,581586604545,582255731520,582270400065,582291382560,582321455715,582323545185,589032343155,589067998230,589585392405,590076997665,590140932435,590144090640,590291952945,590295077430,590360236320,590379958800,590380020000,619134015105,619591460115,623362008960,623362209120,623377938000,623397798720,623695643910,624154801155,624248768355,624417916680,624423012180,627121276545,627388540800,627388541040,627388602240,627388602480,627388741200,627404269440,627439843440,628012110870,628012417350,628526441475,628548374580,629029756995,629045999700,629085114435,629234927460,629235213060,629235213315,629334544485,631712675910,631767369510,632469030240,632524603680,632524665120,632539916160,632559900000]

private def p23 : Array Nat := #[632560177440,632841265410,636243806325,636292896855,636479895120,636495623760,636602160720,637056124770,637353357330,637407339345,637407462225,637554156165,637822727685,637858701330,637890158610,637909021185,637923643425,637923643905,637926592545,637926593025,637926715425,640326730755,640795312455,640831352850,640879706370,641702372400,641702572560,642152620290,642216298020,642221556240,644601755400,645439432065,645629477235,645642289440,645658079490,645713375520,645725909025,645728965680,646146327555,646426608945,646467244065,649081460835,649186070595,649480905990,649665579045,650290410000,650722562880,650743252065,650772496995,650790638595,653377410870,653472642885,653479919955,653479989315,653964828690,653966856225,653966856705,653996285970,654015148545,654032719905,654032842785,654201520740,654301212960,654479672625]

private def p24 : Array Nat := #[654501691425,654568461360,654719464470,654733304640,654747919185,654748042545,654749094720,654784745985,654816924675,654817169475,654820058160,5210711160,5257897080,5427832185,9500718360,9984107655,13507139400,14265444375,14651851335,14652285255,14856315945,17551295865,17768736855,17837725785,22169195655,22420801305,22437578775,23680140825,23724257865,23726224425,23741030985,26613193080,26613223815,26644650360,26714718585,26882423175,27181390215,27956352825,27986696535,30402774585,30939644265,35739887385,35820626505,40871597925,69379261545,69635221320,69681562230,69682407240,78232443240,78271244040,78272288520,78274393350,79259338245,79780410720,81726167400,81726628440,82214127975,82258975080,82259301480,82275752295,82718578440,82796171880,82956265095,82984920840]

private def p25 : Array Nat := #[83253352200,83521736790,83525668950,83559993990,83620040790,83638779990,83794875510,86745942405,86746170630,86841586950,86863315590,86864196870,87249019800,87294382215,87301321320,87562752135,90254354280,90264729990,90265037190,90265191030,90265192230,91009483815,91009483890,91271362950,91271670150,91271823990,91271825190,91275998760,91277058855,91378189095,91378360455,91855419540,91855819380,92124123780,92661033060,95649035160,95656550535,96993804855,98837087640,98837108040,98894554440,99595330710,99631827270,99726199110,107966133600,107981723520,108251997960,108719667270,108753471240,109021841160,109102580280,109119357495,137781262425,137781327705,137846158905,138318125145,138318279960,138383029785,138401838360,138832808295,138838053255,138886611735,139473524280,139942455105]

private def p26 : Array Nat := #[139976934705,139995673425,141839139705,141857015865,141871572825,141893788995,142623655785,142666126470,142677968790,142695753480,142695753735,142695924840,143126915145,143200028820,143220237060,143230650120,143428696455,143432628615,143432812935,143437007220,143438409795,143438410755,143438410800,143719498500,143752628580,143767651845,143772628560,143772767040,144002320710,144004286820,144158713155,144204720240,144204781680,144204920160,144220587360,144240232320,144240293760,144240509760,144240571200,144256238400,144256300080,144275883600,144284542275,144291423555,144291792195,144291811395,144291812355,150392563545,150392629335,150668283990,150719463510,150750037080,151734225255,151956051975,152229139590,152539992150,154971699510,155525323125,156772677525,156772800405,156818182245,156867172725,156867588885,156893261925]

private def p27 : Array Nat := #[157055156325,157086148485,158970512535,158989490535,159071156295,159073583415,159185795145,159185795460,159185995380,159286495560,159290243220,159336826440,159341622900,159342030900,159720572025,159829278855,160549081140,160549143300,160668151875,161065035540,161087501940,161128478355,161171571060,163277387865,163367295045,163561355655,163565287815,163565472135,163571068995,163571069955,163571070000,164291253015,164292297585,164567988615,164571920775,164572105095,164575674420,164577701955,164577702915,164577702960,164601889140,164670046260,164685754695,164710332180,164710412355,164710580595,164710780995,165092333715,165155248515,165155475795,165172754820,165231792195,165378880515,165423814995,165423845715,165441193875,165475340340,165743710260,165764599860,167926696005,167929645140,168385675350,168410300760,168464613765]

private def p28 : Array Nat := #[168468435990,168468497670,168468680790,168468742470,168628873605,168712755510,168721146165,168721200645,168989569380,169005482340,169005682740,169119155475,169136375955,169136556420,169181780355,169258008915,169258079235,169258324035,169673427300,169701632340,169702615365,169736161635,169752478005,169923188820,169971050565,169971564645,169986840675,169987301715,170059118100,170060238915,170060484675,170060485635,171873571665,172138001670,172190425860,172225738080,172731142230,172762416390,172999512165,173165185380,173165601540,173208592695,173251432500,173259557220,173259973635,173298418035,173494734915,173494857780,173536269315,173536444755,173567971395,173684234565,173684331285,173700827475,173701073235,173761710390,173778483525,173779466580,173779470675,173779716435,173787926595,174218237460,174219138915,174239081520]

private def p29 : Array Nat := #[174281807715,174299563875,174304883715,174336325125,176370967875,176468215920,176488338240,176496796995,176503678275,176504005680,176504046915,176504066115,176504067075,177000707400,177170880120,177170969880,177173895285,177192793350,177217820520,177218216280,177288382485,177439408500,177486263940,177544902420,177561862500,177570137655,177707964180,177843996435,177979201605,177998226240,178024114245,178057660515,178058190915,178074433620,178108249680,178108388400,178111144725,178111512885,178113302595,178113478995,178247636805,178258404675,178261542405,178263361380,178263646980,178264691460,178265285955,178265613120,178265654595,178265673795,178265674755,178342868340,178343211060,178349163795,178359657795,178360026435,178364941635,178365219075,178365219120,178365219600,206470215240,206580315720,206583525960,207522113895]

private def p30 : Array Nat := #[207538887015,207570243975,207838613895,208059929160,208122843720,208346027415,210491631960,210491696985,210523084905,210523154265,210528461400,210575647320,211532552070,211532916630,211532943990,211611521670,211611644550,211611648630,211644733800,211872150120,211900465815,212133828360,212416631430,212416874790,212989149270,213007749750,215091871830,215100979590,215101310070,215110153320,215173326600,215174371080,216111548055,216111548775,216158734695,216159315975,216379984215,216380313735,223645993320,223648700790,223733776470,223741563495,223750410870,223764174600,223765234950,224840343810,225773585760,225880122720,225895851360,227654707305,227654735910,227654773095,227654799975,227658582375,227671116135,227671480425,227768682855,227790637095,227910362775,228327692295,228724283490,228848136210,229260949890,229529389410]

private def p31 : Array Nat := #[229672108050,229782210450,229798005090,230050776690,230066505510,230187665250,232205329815,232621611015,233287812210,233392668930,233430270210,236296939800,236568512550,237454297170,237722670210,237724828770,238712588370,240539542905,240611759655,240791996790,241861871250,245157229830,245165752950,246172632870,246277015650,246293792610,246760875270,275186726745,275572267125,279293618265,279983957910,279985885800,280020619350,280079006040,280079010165,280095779160,280096236120,280115114070,280135926360,280136909445,280137723990,280574849640,280792020375,280792081815,280835945880,280835949975,280876953735,280877015175,283519768935,283578303255,283625489175,284299388805,284374431765,285353384325,285367208325,285398296965,285398894085,285448157205,285621696405,285621819765,285767391030,285890131845,285904078965,285984503895]

private def p32 : Array Nat := #[288071551320,288071616855,288132507480,288141374760,288158144550,288158451750,288158655750,288172970070,288175059030,288184731525,288189744390,288190113030,288325341285,288326385765,289794065670,289801377360,290197956480,290198156640,290213823840,290285187360,290285187585,290313082725,290315048805,290315110245,290320699680,296725018920,296731312695,300668168565,300668244600,300699690360,300801004935,300923851320,300924741015,301009503015,301033732440,302040819735,302048182785,302049790065,302111096850,302111096865,302111097345,302144161905,302149403505,302149497090,302149497345,302149742625,302796855090,303066068865,303080633730,303097410945,303097545585,303097656705,303097677105,303150667890,303150671985,304979777880,305485920405,305486043285,305530955925,305623597845,305634084885,305639134725,305854513410,305907504720]

private def p33 : Array Nat := #[305907781920,306343643490,307110252645,307496097360,313842173190,313858884870,314089801845,314170226775,314373076485,314428172160,314428172400,314444378625,314464162080,314472273765,314474239845,314474301285,314479486545,314479551840,314479552080,314479609425,315145876245,315177325335,315235725345,315282817905,315468828930,315730564965,315732531045,315732592485,315736154130,315736786770,315737198850,315737777745,315737900625,315767611410,315783910770,315784261650,315800692305,315800815185,315804045840,315804168705,315804168720,343918679175,343922715000,343923791970,343941747495,344291836695,344539619655,344560505415,344562229575,345266799225,345343497255,347962767750,347963074950,347963228790,347963229990,348000957000,348002657415,348002747175,348016382760,348802548375,348969400710,348969707910,348969861750,348969862950]

private def p34 : Array Nat := #[349070499960,349076398200,349506279300,349506643860,349553465220,349553764500,349553858340,349553919780,349620549960,350090650260,352212039240,352263430935,352297959735,352506509700,352506709620,352615559220,353848359300,353848885620,354359349315,356505822345,356508066375,356525807175,356587673895,356587743255,356592658455,356618166855,356635907655,356639655975,356640101415,356641752615,356757312135,357040162455,357715478370,358236558450,358787346450,358899795570,361053430680,361742010210,361742426640,363252376080,363331019280,363334951440,363335135760,369638930820,369639391860,369762050820,369771952500,369777779460,369779745540,369795204900,369912529815,369928194195,370058283015,370241177895,370316154690,370331944770,370458329970,370585055745,371383667010,371557679475,371557756995,371668227075,371817924720,371833903140]

private def p35 : Array Nat := #[371837708160,373934139780,374577629250,378017047575,378604187715,378872534850,382661232420,382813504260,382898106435,383074715430,383195875170,383385035280,383463678480,383467610640,383467794960,384400844610,384416757570,384450303780,384470311440,384474243600,384474427920,384501483300,384521429520,384521613840,412662204210,413191919385,413430022455,413697409815,413711765880,413728782105,413728867095,413779112985,414265718040,414537290295,416688846210,416704403250,417778926375,417779097720,417958761075,418073561475,418088829495,420979708785,420979770135,421720573335,421720593495,421805457735,422253790995,422257443735,422299400580,422316704055,422383793175,422392641300,422392721460,422807882115,422808127875,422870796435,423121999635,423139231635,423147696180,423212945475,423326324820,425295357975,425358529575,426545465490]

private def p36 : Array Nat := #[426619011090,426666197010,426688069650,426703613970,426703798290,429519218835,429535607175,429616828755,429640851795,429653045895,429656200995,429773918775,429773919015,429858521895,430039077255,430847398455,430872688785,430873023345,430896712065,430959503745,430959626625,430960115745,430973719335,430998422385,431645873970,431914964865,431915087745,431915218305,431915291505,431946564465,431946565425,431999690865,432033241170,433844221080,433927113015,433929528345,433946109975,433951228215,434063440260,434063901300,434102693940,434103138420,434136711975,434180231235,434203947060,434204254275,434204254980,434213238900,434213777460,434219000580,434219528820,434332275060,434447075475,434447075715,434472686340,434482792455,434487968115,434488148340,434488215315,434618142855,434665687335,434740664130,434867631000,434867763345]

private def p37 : Array Nat := #[434868752775,434882839410,434891686455,434891686695,434899555185,434899597335,434915938695,434915940375,434916368775,434923733025,434924226930,434925760545,435009226545,435019585650,435019712625,436093388610,436210925940,436242434160,436258412580,436262217840,436262633760,436277876850,436278423840,442466715960,442521358905,442923030675,444531430545,444616753665,444883017795,447298423155,447299022915,447369721620,447372136515,447805925265,447837382545,447877350705,448022081940,448172132115,448172332035,448557962385,448560010515,448649045040,448711959600,452165900370,452166254625,452171477505,452355703155,452355780675,452364539940,452381016375,452384551425,452432431140,452439785760,452450322195,452450522115,452452222770,452455437360,453159960915,453160030275,453174633585,453191410545,453191626785,453193715745,453210350640]

private def p38 : Array Nat := #[453210412080,453210550560,453241807920,453241869360,453242007840,481595528040,481934516580,481982419545,482132264595,482447950185,483509027160,485390361705,485407138665,486273224790,486273533190,486558468150,486716039940,486784114755,486945662340,489702904680,490032400710,490500358230,490575315030,490575499350,490590983190,490591043670,490706404245,490759880805,490843747845,490852079670,490859475045,490859476485,490859597925,491112194100,491127922740,491128029540,491128229940,491797023060,491825162565,491841478995,491857725750,491929145445,492062509125,492126160950,492127144035,492182786115,492182787075,492183032835,493994977560,494073435240,494073569880,494266550310,494349079590,494483574885,495012370530,495152334930,495373811730,495420997650,496410626130,498526818390,498621190230,498759571605,498804484245,499173950085]

private def p39 : Array Nat := #[500768641125,500769625680,502536612150,502569978150,503426648130,503473834050,504928364610,507410743635,508307976720,508956062865,508957988115,508958151315,508987478865,508987521345,508987786545,509314609680,515702589750,516009570405,516034672980,516043063635,516043132995,516088161045,516089198100,516090495315,516090564675,516244455510,516274850130,516521593125,516570683685,516571079445,516573632850,516781334580,517091639955,517160043795,517846873440,517866595680,517867856385,517879190115,517879506195,517896086550,517915018515,517917192705,520029898245,520096990470,520231458900,520336982355,520337051715,520580764710,520901301765,521091945570,521135130660,521138145330,521343861075,521394205200,521438302275,521857615200,521860809315,521873544000,521905721955,521906704950,521912144385,521922495030,521928978960,550348736145]

private def p40 : Array Nat := #[550367352465,550380005265,550601322825,550604469780,550669459785,554897312070,555434468100,555436434180,555702487380,558401615505,558401735025,558420416865,558420539025,558433069425,558433072785,558450825105,558456067905,558472844865,558503327025,558504371505,559309471830,559425984885,559426277685,559439743350,559503456615,559546761525,559806613860,559846350900,559846658100,560041314195,560041914420,560049778755,560075461635,560114783235,560231291205,560231387925,560247884115,560248129875,560251364160,560308767030,560326527315,560326773075,560334913875,560377116240,560382170115,560784172035,560786138160,560812091220,560813074245,560828864355,560851940355,560868037635,560870002755,560880571440,562662044265,562732025385,562748802345,562914685590,562993199430,563985401745,563985467025,564093002865,567045871395,567478925205]

private def p41 : Array Nat := #[567523960725,567599456565,567599825685,571288404585,571351639065,571607687940,571609204515,571834726755,571877885715,572038485825,572038530705,572109852705,572146062450,572157601425,572193253185,572892190500,573160629780,573211609380,573697300260,575583372585,575600268585,575619142695,575647589145,575887574820,575950303860,575950758660,576218740500,577021085460,577406981265,577407063345,577407104145,577409192595,577438561425,577460249745,577997402145,579924546585,580361983635,580380543315,580380789075,580408863045,580434026805,580459186515,580512670485,580512724485,580668904470,580668964950,580699359570,580782416130,580895783250,580900696725,580900819605,580911327570,580937343765,580937397765,580951017810,581205767700,581433513105,581466412035,581474521155,581498905875,581507753265,581516149395,581518238865,581518528545]

private def p42 : Array Nat := #[581587571760,582238942305,582241891350,582255731760,582255793200,582276436995,582291105120,582291444225,582307172865,582310244385,582323668545,582342485040,582342623760,582342684960,588969894915,589053760515,589055410515,589055479875,589055725635,589066294320,589070087700,589071140115,589338796290,589753968450,589769881410,589803427620,589809325890,589871588100,590062358595,590095798305,590095798785,590142899505,590143951920,590292005985,590308795440,590308856880,590324385120,590344169040,590344446240,590344507905,590359897680,590360236545,590363308065,590374519395,590395548720,590395687440,619350226200,620391323160,623377799040,623377876320,623377876560,623413527360,623433172320,623614650120,623659747110,624153344100,624153528420,624517665540,627140016225,627152807025,627174496065,627206026545,627342533955,627404408160]

private def p43 : Array Nat := #[627404469600,627424330800,627459704160,627459765600,627468363075,627475244355,627475432800,627475612995,627475632195,627475633155,627878217240,628142446200,628142535960,628189386600,628189782360,628410974580,628457830020,628516468500,628761325620,628817482755,628964591685,628966842420,628969792320,629029226595,629079954480,629082886245,629229970755,629236852035,629237179200,629237220675,629237239875,629237240835,629279905635,629297657460,629297661795,629298065460,629321044035,629331223875,629331474000,629331592515,629336507715,629336785155,629336785200,629336785680,631713067590,631997826885,632453363280,632468891760,632469091680,632524249200,632539977840,632557733970,632559838800,632575567200,632575628880,632575844640,632575906320,632723374695,632723499015,632777873250,632810668050,632824553730,632840787810,633039300615]

private def p44 : Array Nat := #[636212445285,636243437445,636293185845,636479756160,636479756400,636479833680,636495562080,636495623685,636586709280,636586709520,636594820965,636596787045,636596848485,636602033745,636602156625,636602437920,637050165000,637056479490,637268231025,637299872535,637323804705,637324849410,637358272545,637403141970,637405365105,637554296325,637591376130,637853112165,637854417525,637855078245,637855139685,637859333970,637859746050,637860324945,637860447825,637903774005,637906457970,637906808850,637923239505,637923362385,637923366480,637926593040,637926715905,637926715920,640059450135,640327812900,640596313875,640772753190,640789415025,640830936930,640864960770,640893851490,640893912930,641076758040,641083073040,641161716240,641165648400,641165832720,641579829120,641595557760,641595835440,641615819010,641631547650,641681393730]

private def p45 : Array Nat := #[641686704960,641686782480,641702433840,641931419700,642101158260,642168348930,642168349200,642172281360,642172465680,642218264130,642218606850,642219467280,642219651600,644314502535,644550690120,644555670900,644806280580,644866914420,644921440020,645374421105,645377623410,645405878385,645410291970,645456678930,645458305905,645460403025,645606360960,645606638640,645622089600,645622367280,645629231475,645629308995,645642350850,645658079745,645662778225,645663240225,645713175360,645713236800,645713314080,645721760535,645723849075,645723850515,645724050435,645725692785,645726154785,646166103315,646166417475,646414615155,646414758915,646464938865,646465155105,646476735255,646480667505,646480883745,646483878960,646483940400,646484078880,646515336240,646515397680,646515536160,648612558360,648850716240,649080477780,649097250885]

private def p46 : Array Nat := #[649100200020,649215424005,649217704275,649383510405,649418836050,649446179160,649482011670,649701261345,649754530305,650243224080,650290271280,650706695520,650706772800,650758152720,650761163265,650792743425,652904437605,653389161795,653396043075,653396411715,653396430915,653396431875,653478269955,653490414915,653490783555,653495698755,653495976195,653495976240,653495976720,653911352085,653959239525,653961205605,653961267045,653965461330,653965873410,654012585330,654012936210,654029770785,654029771265,654032511825,654032720400,654032843265,654032843280,654178477890,654194390850,654201479940,654232215810,654233835330,654247944450,654247944720,654251876880,654252061200,654280429620,654297859650,654298202370,654299062800,654299247120,654301151760,654484701555,654486798675,654512902455,654518002545,654518218785,654529798935]

private def p47 : Array Nat := #[654533731185,654536942640,654537004080,654537142560,654565441875,654568399920,654568599840,654716462385,654719586870,654733366320,654747849825,654748706115,654748894800,654749074755,654753989955,654754185555,654754267395,654754267440,654754267920,654769017345,654784745505,654787487025,654787695120,654787817985,654787818000,654801176130,654801518850,654802379280,654802563600,654816904515,654816924720,654817170480,654817181955,654817182000,654817182480,654819152385,654819152400,654819275280,654820118595,654820119555,654820131075,654820131120,654820131600,654820253955,654820254000,654820254480,654820257825,654820258305]

private def permTable : Array (Array Nat) := #[p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44,p45,p46,p47]

private def unpackClass : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, word => if word = 0 then [] else (word % 1024) :: unpackClass k (word >>> 10)

private def unpackExtensions : List Nat → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | b :: bs, w =>
    let idx := (w >>> 11) % 4096
    (b, w % 2048, permTable[idx / 64]![idx % 64]!) :: unpackExtensions bs (w >>> 23)

private def row (bs groups : List Nat) (w : Nat) : Row :=
  ⟨bs, groups.map (unpackClass 5), unpackExtensions ((quickTripleMasks 10).filter (quickFits bs)) w⟩

private def b0 : Array (List Nat) := #[[],[7],[7,25],[7,56],[7,25,97],[7,25,42],[7,25,98],[7,25,224],[7,56,448],[7,25,97,385],[7,25,42,97],[7,25,97,138],[7,25,97,386],[7,25,97,896],[7,25,42,52],[7,25,42,84],[7,25,42,196],[7,25,42,448],[7,25,98,388],[7,25,98,168],[7,25,98,392],[7,25,98,896],[7,25,224,800],[7,25,42,97,385]]

private def b1 : Array (List Nat) := #[[7,25,97,385,522],[7,25,42,82,97],[7,25,42,97,146],[7,25,42,97,386],[7,25,42,84,97],[7,25,42,97,148],[7,25,42,97,388],[7,25,42,97,896],[7,25,97,138,290],[7,25,97,138,770],[7,25,97,138,148],[7,25,97,138,276],[7,25,97,138,164],[7,25,97,138,292],[7,25,97,138,388],[7,25,97,138,772],[7,25,97,138,416],[7,25,97,138,800],[7,25,97,138,896],[7,25,97,386,644],[7,25,97,386,648],[7,25,42,52,448],[7,25,42,84,224],[7,25,42,84,416]]

private def b2 : Array (List Nat) := #[[7,25,42,84,896],[7,25,42,196,336],[7,25,42,196,784],[7,25,42,196,832],[7,25,98,168,388],[7,25,98,388,552],[7,25,98,392,672],[7,25,42,82,97,385],[7,25,42,97,146,385],[7,25,42,97,385,530],[7,25,42,97,385,642],[7,25,42,84,97,385],[7,25,42,97,148,385],[7,25,42,97,385,532],[7,25,42,97,385,644],[7,25,97,385,522,532],[7,25,97,385,522,548],[7,25,97,385,522,672],[7,25,42,76,82,97],[7,25,42,82,97,140],[7,25,42,82,97,388],[7,25,42,82,97,200],[7,25,42,82,97,392],[7,25,42,82,97,896]]

private def b3 : Array (List Nat) := #[[7,25,42,97,146,268],[7,25,42,84,97,146],[7,25,42,97,146,276],[7,25,42,97,146,196],[7,25,42,97,146,324],[7,25,42,97,146,772],[7,25,42,97,146,776],[7,25,42,97,146,304],[7,25,42,97,146,336],[7,25,42,97,146,784],[7,25,42,97,146,448],[7,25,42,97,146,832],[7,25,42,84,97,386],[7,25,42,97,148,386],[7,25,42,97,386,532],[7,25,42,97,386,644],[7,25,42,97,386,648],[7,25,42,97,208,386],[7,25,42,97,386,592],[7,25,42,97,386,656],[7,25,42,84,97,896],[7,25,42,97,148,324],[7,25,42,97,148,772],[7,25,42,97,148,448]]

private def b4 : Array (List Nat) := #[[7,25,42,97,148,832],[7,25,42,97,148,896],[7,25,42,97,388,656],[7,25,97,138,148,290],[7,25,97,138,276,290],[7,25,97,138,290,532],[7,25,97,138,290,552],[7,25,97,138,290,328],[7,25,97,138,290,584],[7,25,97,138,208,290],[7,25,97,138,290,592],[7,25,97,138,290,656],[7,25,97,138,290,784],[7,25,97,138,148,770],[7,25,97,138,276,770],[7,25,97,138,292,770],[7,25,97,138,176,770],[7,25,97,138,304,770],[7,25,97,138,148,416],[7,25,97,138,148,800],[7,25,97,138,148,896],[7,25,97,138,276,416],[7,25,97,138,276,672],[7,25,97,138,276,896]]

private def b5 : Array (List Nat) := #[[7,25,97,138,164,208],[7,25,97,138,164,336],[7,25,97,138,164,400],[7,25,97,138,164,784],[7,25,97,138,164,896],[7,25,97,138,292,592],[7,25,97,138,292,400],[7,25,97,138,292,656],[7,25,97,138,292,784],[7,25,97,138,292,896],[7,25,97,138,388,784],[7,25,97,138,388,672],[7,25,97,138,388,800],[7,25,97,138,416,772],[7,25,97,138,416,704],[7,25,97,138,416,832],[7,25,97,386,644,776],[7,25,97,386,648,800],[7,25,42,84,224,896],[7,25,42,84,416,704],[7,25,42,196,336,416],[7,25,42,196,336,672],[7,25,42,196,336,896],[7,25,98,168,336,388]]

private def b6 : Array (List Nat) := #[[7,25,98,168,388,592],[7,25,42,82,97,385,642],[7,25,42,76,82,97,385],[7,25,42,82,97,140,385],[7,25,42,82,97,385,524],[7,25,42,82,97,385,644],[7,25,42,82,97,200,385],[7,25,42,82,97,385,584],[7,25,42,82,97,385,648],[7,25,42,97,146,322,385],[7,25,42,97,146,385,578],[7,25,42,97,146,268,385],[7,25,42,97,146,385,524],[7,25,42,97,146,164,385],[7,25,42,97,146,292,385],[7,25,42,97,146,385,548],[7,25,42,97,146,324,385],[7,25,42,97,146,385,580],[7,25,42,97,146,385,584],[7,25,42,97,146,385,648],[7,25,42,97,146,385,776],[7,25,42,97,146,385,672],[7,25,42,97,146,385,800],[7,25,42,97,146,385,832]]

private def b7 : Array (List Nat) := #[[7,25,42,97,385,524,530],[7,25,42,84,97,385,530],[7,25,42,97,148,385,530],[7,25,42,97,385,530,548],[7,25,42,97,196,385,530],[7,25,42,97,385,530,580],[7,25,42,97,385,530,644],[7,25,42,97,385,530,648],[7,25,42,97,208,385,530],[7,25,42,97,385,530,672],[7,25,42,97,385,530,704],[7,25,42,84,97,385,642],[7,25,42,97,276,385,642],[7,25,42,97,385,532,642],[7,25,42,97,385,642,772],[7,25,42,97,385,642,776],[7,25,42,97,208,385,642],[7,25,42,97,336,385,642],[7,25,42,97,385,592,642],[7,25,42,97,385,642,784],[7,25,42,97,148,385,832],[7,25,42,97,385,532,704],[7,25,42,97,385,644,784],[7,25,97,385,522,532,672]]

private def b8 : Array (List Nat) := #[[7,25,97,385,522,548,592],[7,25,97,385,522,548,656],[7,25,42,52,76,82,97],[7,25,42,76,82,97,148],[7,25,42,76,82,97,388],[7,25,42,76,82,97,896],[7,25,42,82,97,140,276],[7,25,42,82,97,140,324],[7,25,42,82,97,140,772],[7,25,42,82,97,140,176],[7,25,42,82,97,140,304],[7,25,42,82,97,140,400],[7,25,42,82,97,140,784],[7,25,42,82,97,140,448],[7,25,42,82,97,140,832],[7,25,42,82,97,140,896],[7,25,42,82,97,200,388],[7,25,42,82,97,388,584],[7,25,42,82,97,388,648],[7,25,42,82,97,200,304],[7,25,42,82,97,200,784],[7,25,42,82,97,392,656],[7,25,42,82,97,392,704],[7,25,42,84,97,146,268]]

private def b9 : Array (List Nat) := #[[7,25,42,97,146,268,532],[7,25,42,97,146,196,268],[7,25,42,97,146,268,580],[7,25,42,97,146,268,448],[7,25,42,97,146,268,704],[7,25,42,84,97,146,164],[7,25,42,84,97,146,292],[7,25,42,84,97,146,388],[7,25,42,84,97,146,772],[7,25,42,84,97,146,416],[7,25,42,84,97,146,800],[7,25,42,84,97,146,896],[7,25,42,97,146,276,548],[7,25,42,97,146,196,276],[7,25,42,97,146,276,580],[7,25,42,97,146,276,644],[7,25,42,97,146,276,648],[7,25,42,97,146,276,776],[7,25,42,97,146,276,416],[7,25,42,97,146,276,672],[7,25,42,97,146,276,800],[7,25,42,97,146,276,448],[7,25,42,97,146,276,704],[7,25,42,97,146,276,832]]

private def b10 : Array (List Nat) := #[[7,25,42,97,146,276,896],[7,25,42,97,146,196,772],[7,25,42,97,146,196,776],[7,25,42,97,146,196,304],[7,25,42,97,146,196,336],[7,25,42,97,146,196,784],[7,25,42,97,146,196,832],[7,25,42,97,146,324,644],[7,25,42,97,146,324,776],[7,25,42,97,146,324,560],[7,25,42,97,146,324,592],[7,25,42,97,146,324,784],[7,25,42,97,146,324,416],[7,25,42,97,146,324,672],[7,25,42,97,146,324,800],[7,25,42,97,146,324,704],[7,25,42,97,146,324,896],[7,25,42,97,146,304,772],[7,25,42,97,146,336,772],[7,25,42,97,146,448,772],[7,25,42,97,146,336,776],[7,25,42,97,146,448,776],[7,25,42,97,146,336,416],[7,25,42,97,146,336,672]]

private def b11 : Array (List Nat) := #[[7,25,42,97,146,336,800],[7,25,42,97,146,336,704],[7,25,42,97,146,336,896],[7,25,42,97,146,448,784],[7,25,42,84,97,386,644],[7,25,42,84,97,386,648],[7,25,42,84,97,386,656],[7,25,42,97,148,324,386],[7,25,42,97,148,386,580],[7,25,42,97,148,386,772],[7,25,42,97,148,386,648],[7,25,42,97,148,386,776],[7,25,42,97,148,336,386],[7,25,42,97,148,386,592],[7,25,42,97,148,386,784],[7,25,42,97,148,386,672],[7,25,42,97,148,386,800],[7,25,42,97,148,386,704],[7,25,42,97,148,386,832],[7,25,42,97,208,386,532],[7,25,42,97,386,532,672],[7,25,42,97,386,532,704],[7,25,42,97,386,644,776],[7,25,42,97,208,386,644]]

private def b12 : Array (List Nat) := #[[7,25,42,97,336,386,644],[7,25,42,97,386,592,644],[7,25,42,97,386,644,784],[7,25,42,97,386,648,800],[7,25,42,97,386,648,832],[7,25,42,97,208,386,784],[7,25,42,97,386,656,832],[7,25,42,97,148,324,592],[7,25,42,97,148,324,784],[7,25,42,97,148,324,896],[7,25,42,97,148,448,772],[7,25,42,97,388,656,832],[7,25,97,138,148,290,324],[7,25,97,138,148,290,580],[7,25,97,138,148,290,552],[7,25,97,138,148,290,328],[7,25,97,138,148,290,584],[7,25,97,138,148,290,560],[7,25,97,138,148,290,336],[7,25,97,138,148,290,592],[7,25,97,138,148,290,784],[7,25,97,138,148,290,832],[7,25,97,138,196,276,290],[7,25,97,138,276,290,580]]

private def b13 : Array (List Nat) := #[[7,25,97,138,276,290,552],[7,25,97,138,276,290,328],[7,25,97,138,276,290,584],[7,25,97,138,276,290,776],[7,25,97,138,208,276,290],[7,25,97,138,276,290,592],[7,25,97,138,276,290,656],[7,25,97,138,276,290,704],[7,25,97,138,290,328,532],[7,25,97,138,290,532,776],[7,25,97,138,290,336,532],[7,25,97,138,290,400,532],[7,25,97,138,290,532,672],[7,25,97,138,290,448,532],[7,25,97,138,290,532,704],[7,25,97,138,290,532,832],[7,25,97,138,290,532,896],[7,25,97,138,290,584,672],[7,25,97,138,290,584,896],[7,25,97,138,208,290,784],[7,25,97,138,208,290,832],[7,25,97,138,208,290,896],[7,25,97,138,290,592,896],[7,25,97,138,290,656,832]]

private def b14 : Array (List Nat) := #[[7,25,97,138,290,704,784],[7,25,97,138,276,656,770],[7,25,97,138,276,672,770],[7,25,97,138,208,292,770],[7,25,97,138,292,336,770],[7,25,97,138,292,592,770],[7,25,97,138,304,672,770],[7,25,97,138,304,704,770],[7,25,97,138,148,416,832],[7,25,97,138,276,416,704],[7,25,97,138,276,672,832],[7,25,97,138,164,336,896],[7,25,97,138,164,400,832],[7,25,97,138,292,592,896],[7,25,97,138,292,400,704],[7,25,97,138,292,400,832],[7,25,97,138,292,656,832],[7,25,97,138,292,704,784],[7,25,42,76,82,97,385,642],[7,25,42,82,97,140,385,642],[7,25,42,82,97,268,385,642],[7,25,42,82,97,385,642,772],[7,25,42,82,97,200,385,642],[7,25,42,82,97,328,385,642]]

private def b15 : Array (List Nat) := #[[7,25,42,82,97,385,642,776],[7,25,42,52,76,82,97,385],[7,25,42,76,82,97,148,385],[7,25,42,76,82,97,385,532],[7,25,42,76,82,97,385,644],[7,25,42,82,97,140,276,385],[7,25,42,82,97,140,385,532],[7,25,42,82,97,140,292,385],[7,25,42,82,97,140,385,548],[7,25,42,82,97,140,324,385],[7,25,42,82,97,140,385,580],[7,25,42,82,97,140,385,772],[7,25,42,82,97,140,328,385],[7,25,42,82,97,140,385,584],[7,25,42,82,97,140,385,776],[7,25,42,82,97,140,176,385],[7,25,42,82,97,140,304,385],[7,25,42,82,97,140,385,560],[7,25,42,82,97,140,385,656],[7,25,42,82,97,140,385,784],[7,25,42,82,97,140,385,672],[7,25,42,82,97,140,385,800],[7,25,42,82,97,140,385,704],[7,25,42,82,97,140,385,832]]

private def b16 : Array (List Nat) := #[[7,25,42,82,97,200,385,524],[7,25,42,82,97,176,385,524],[7,25,42,82,97,385,524,560],[7,25,42,82,97,385,524,656],[7,25,42,82,97,385,524,672],[7,25,42,82,97,385,524,704],[7,25,42,82,97,200,385,644],[7,25,42,82,97,328,385,644],[7,25,42,82,97,385,584,644],[7,25,42,82,97,385,644,776],[7,25,42,82,97,176,200,385],[7,25,42,82,97,200,304,385],[7,25,42,82,97,200,385,560],[7,25,42,82,97,200,385,656],[7,25,42,82,97,200,385,784],[7,25,42,82,97,385,560,584],[7,25,42,82,97,385,584,656],[7,25,42,82,97,385,648,784],[7,25,42,82,97,385,648,800],[7,25,42,82,97,385,648,832],[7,25,42,97,146,268,322,385],[7,25,42,97,146,322,385,524],[7,25,42,97,146,200,322,385],[7,25,42,97,146,322,385,584]]

private def b17 : Array (List Nat) := #[[7,25,42,97,146,322,385,776],[7,25,42,97,146,268,385,578],[7,25,42,84,97,146,385,578],[7,25,42,97,146,385,532,578],[7,25,42,97,146,196,385,578],[7,25,42,97,146,324,385,578],[7,25,42,97,146,385,578,772],[7,25,42,97,146,200,385,578],[7,25,42,97,146,328,385,578],[7,25,42,97,146,385,578,776],[7,25,42,97,146,304,385,578],[7,25,42,97,146,336,385,578],[7,25,42,97,146,385,578,784],[7,25,42,84,97,146,268,385],[7,25,42,97,146,268,385,532],[7,25,42,97,146,164,268,385],[7,25,42,97,146,268,385,548],[7,25,42,97,146,196,268,385],[7,25,42,97,146,268,385,580],[7,25,42,97,146,268,385,644],[7,25,42,97,146,268,385,672],[7,25,42,97,146,268,385,704],[7,25,42,97,146,164,385,524],[7,25,42,97,146,292,385,524]]

private def b18 : Array (List Nat) := #[[7,25,42,97,146,196,385,524],[7,25,42,97,146,324,385,524],[7,25,42,97,146,304,385,524],[7,25,42,97,146,385,524,560],[7,25,42,97,146,336,385,524],[7,25,42,97,146,385,524,592],[7,25,42,97,146,385,524,784],[7,25,42,97,146,385,524,672],[7,25,42,97,146,385,524,800],[7,25,42,97,146,385,524,704],[7,25,42,97,146,385,524,832],[7,25,42,97,146,164,328,385],[7,25,42,97,146,164,385,584],[7,25,42,97,146,164,385,776],[7,25,42,97,146,164,385,832],[7,25,42,97,146,292,385,644],[7,25,42,97,146,292,385,584],[7,25,42,97,146,292,385,648],[7,25,42,97,146,292,385,776],[7,25,42,97,146,292,336,385],[7,25,42,97,146,292,385,592],[7,25,42,97,146,292,385,784],[7,25,42,97,146,292,385,704],[7,25,42,97,146,292,385,832]]

private def b19 : Array (List Nat) := #[[7,25,42,97,146,324,385,548],[7,25,42,97,146,385,548,584],[7,25,42,97,146,385,548,648],[7,25,42,97,146,385,548,776],[7,25,42,97,146,385,548,592],[7,25,42,97,146,385,548,784],[7,25,42,97,146,385,548,704],[7,25,42,97,146,385,548,832],[7,25,42,97,146,324,385,584],[7,25,42,97,146,324,385,648],[7,25,42,97,146,324,385,776],[7,25,42,97,146,324,385,672],[7,25,42,97,146,324,385,800],[7,25,42,97,146,385,580,648],[7,25,42,97,146,385,580,776],[7,25,42,97,146,385,560,580],[7,25,42,97,146,385,580,784],[7,25,42,97,146,385,580,672],[7,25,42,97,146,385,580,800],[7,25,42,97,146,385,560,584],[7,25,42,97,146,385,584,784],[7,25,42,97,146,385,584,672],[7,25,42,97,146,385,584,800],[7,25,42,97,146,385,560,648]]

private def b20 : Array (List Nat) := #[[7,25,42,97,146,385,592,648],[7,25,42,97,146,385,648,800],[7,25,42,97,146,385,648,832],[7,25,42,97,146,385,592,776],[7,25,42,97,146,385,672,776],[7,25,42,97,146,385,704,776],[7,25,42,97,146,385,672,832],[7,25,42,97,146,385,704,800],[7,25,42,84,97,385,524,530],[7,25,42,97,148,385,524,530],[7,25,42,97,196,385,524,530],[7,25,42,97,385,524,530,672],[7,25,42,97,385,524,530,704],[7,25,42,84,97,385,530,548],[7,25,42,84,97,385,530,644],[7,25,42,84,97,385,530,672],[7,25,42,97,148,385,530,548],[7,25,42,97,148,385,530,580],[7,25,42,97,148,385,530,772],[7,25,42,97,148,385,530,672],[7,25,42,97,148,385,530,800],[7,25,42,97,148,385,530,832],[7,25,42,97,385,530,548,584],[7,25,42,97,385,530,548,648]]

private def b21 : Array (List Nat) := #[[7,25,42,97,208,385,530,548],[7,25,42,97,385,530,548,704],[7,25,42,97,196,385,530,772],[7,25,42,97,196,385,530,648],[7,25,42,97,196,385,530,776],[7,25,42,97,196,385,530,672],[7,25,42,97,196,385,530,800],[7,25,42,97,196,385,530,832],[7,25,42,97,385,530,580,648],[7,25,42,97,208,385,530,580],[7,25,42,97,385,530,580,672],[7,25,42,97,385,530,644,776],[7,25,42,97,208,385,530,644],[7,25,42,97,336,385,530,644],[7,25,42,97,385,530,644,800],[7,25,42,97,385,530,644,832],[7,25,42,97,208,385,530,648],[7,25,42,97,336,385,530,648],[7,25,42,97,385,530,648,800],[7,25,42,97,385,530,648,832],[7,25,42,97,208,385,530,672],[7,25,42,97,208,385,530,800],[7,25,42,97,385,530,672,832],[7,25,42,84,97,385,642,772]]

private def b22 : Array (List Nat) := #[[7,25,42,84,97,385,642,776],[7,25,42,84,97,385,642,784],[7,25,42,97,276,385,580,642],[7,25,42,97,276,385,592,642],[7,25,42,97,276,385,642,800],[7,25,42,97,276,385,642,832],[7,25,42,97,385,532,642,776],[7,25,42,97,385,532,642,800],[7,25,42,97,385,532,642,832],[7,25,42,97,208,385,642,772],[7,25,42,97,336,385,642,772],[7,25,42,97,385,592,642,772],[7,25,97,385,522,532,672,832],[7,25,97,385,522,548,656,832],[7,25,42,52,76,82,97,896],[7,25,42,76,82,97,148,416],[7,25,42,76,82,97,148,800],[7,25,42,76,82,97,148,896],[7,25,42,76,82,97,388,656],[7,25,42,82,97,140,276,416],[7,25,42,82,97,140,276,672],[7,25,42,82,97,140,276,800],[7,25,42,82,97,140,276,896],[7,25,42,82,97,140,176,324]]

private def b23 : Array (List Nat) := #[[7,25,42,82,97,140,324,560],[7,25,42,82,97,140,324,400],[7,25,42,82,97,140,324,656],[7,25,42,82,97,140,324,896],[7,25,42,82,97,140,176,772],[7,25,42,82,97,140,304,772],[7,25,42,82,97,140,400,772],[7,25,42,82,97,140,448,772],[7,25,42,82,97,140,176,832],[7,25,42,82,97,140,304,448],[7,25,42,82,97,140,304,704],[7,25,42,82,97,140,304,832],[7,25,42,82,97,140,304,896],[7,25,42,82,97,140,400,672],[7,25,42,82,97,140,400,800],[7,25,42,82,97,140,400,704],[7,25,42,82,97,140,400,832],[7,25,42,82,97,140,448,784],[7,25,42,82,97,200,304,388],[7,25,42,82,97,200,388,560],[7,25,42,82,97,200,388,784],[7,25,42,82,97,388,648,784],[7,25,42,82,97,388,648,832],[7,25,42,82,97,392,656,800]]

private def b24 : Array (List Nat) := #[[7,25,42,84,97,146,268,416],[7,25,42,84,97,146,268,672],[7,25,42,84,97,146,268,896],[7,25,42,97,146,268,416,532],[7,25,42,97,146,268,532,672],[7,25,42,97,146,268,448,532],[7,25,42,97,146,268,532,704],[7,25,42,97,146,268,532,896],[7,25,42,97,146,196,268,336],[7,25,42,97,146,196,268,592],[7,25,42,97,146,196,268,784],[7,25,42,97,146,196,268,832],[7,25,42,97,146,268,580,784],[7,25,42,97,146,268,580,800],[7,25,42,97,146,268,448,580],[7,25,42,97,146,268,580,896],[7,25,42,84,97,146,164,200],[7,25,42,84,97,146,164,328],[7,25,42,84,97,146,164,776],[7,25,42,84,97,146,292,584],[7,25,42,84,97,146,292,392],[7,25,42,84,97,146,292,648],[7,25,42,84,97,146,292,776],[7,25,42,84,97,146,292,896]]

private def b25 : Array (List Nat) := #[[7,25,42,84,97,146,388,648],[7,25,42,84,97,146,388,776],[7,25,42,84,97,146,388,672],[7,25,42,84,97,146,388,800],[7,25,42,84,97,146,388,704],[7,25,42,84,97,146,388,832],[7,25,42,84,97,146,416,772],[7,25,42,84,97,146,448,772],[7,25,42,84,97,146,416,704],[7,25,42,84,97,146,416,832],[7,25,42,97,146,276,328,548],[7,25,42,97,146,276,548,776],[7,25,42,97,146,276,448,548],[7,25,42,97,146,276,548,832],[7,25,42,97,146,196,276,328],[7,25,42,97,146,196,276,584],[7,25,42,97,146,196,276,776],[7,25,42,97,146,196,276,672],[7,25,42,97,146,196,276,800],[7,25,42,97,146,196,276,832],[7,25,42,97,146,196,276,896],[7,25,42,97,146,276,580,648],[7,25,42,97,146,276,580,776],[7,25,42,97,146,276,416,580]]

private def b26 : Array (List Nat) := #[[7,25,42,97,146,276,580,672],[7,25,42,97,146,276,580,800],[7,25,42,97,146,276,448,580],[7,25,42,97,146,276,580,896],[7,25,42,97,146,276,584,644],[7,25,42,97,146,276,644,776],[7,25,42,97,146,276,644,800],[7,25,42,97,146,276,644,832],[7,25,42,97,146,276,648,832],[7,25,42,97,146,276,416,776],[7,25,42,97,146,276,672,776],[7,25,42,97,146,276,448,776],[7,25,42,97,146,276,704,776],[7,25,42,97,146,276,416,704],[7,25,42,97,146,276,416,832],[7,25,42,97,146,276,448,672],[7,25,42,97,146,276,672,832],[7,25,42,97,146,276,448,800],[7,25,42,97,146,276,704,800],[7,25,42,97,146,196,304,772],[7,25,42,97,146,196,336,772],[7,25,42,97,146,196,336,776],[7,25,42,97,146,196,304,832],[7,25,42,97,146,196,336,416]]

private def b27 : Array (List Nat) := #[[7,25,42,97,146,196,336,672],[7,25,42,97,146,196,336,800],[7,25,42,97,146,196,336,896],[7,25,42,97,146,324,644,776],[7,25,42,97,146,324,592,644],[7,25,42,97,146,324,644,784],[7,25,42,97,146,324,592,776],[7,25,42,97,146,324,416,776],[7,25,42,97,146,324,672,776],[7,25,42,97,146,324,704,776],[7,25,42,97,146,324,560,896],[7,25,42,97,146,324,416,592],[7,25,42,97,146,324,592,672],[7,25,42,97,146,324,592,800],[7,25,42,97,146,324,592,896],[7,25,42,97,146,324,416,784],[7,25,42,97,146,324,672,784],[7,25,42,97,146,324,704,784],[7,25,42,97,146,324,416,704],[7,25,42,97,146,324,704,800],[7,25,42,97,146,304,704,772],[7,25,42,97,146,336,416,772],[7,25,42,97,146,336,672,772],[7,25,42,97,146,336,704,772]]

private def b28 : Array (List Nat) := #[[7,25,42,97,146,336,416,776],[7,25,42,97,146,336,672,776],[7,25,42,97,146,336,704,776],[7,25,42,97,146,336,416,704],[7,25,42,97,146,336,704,800],[7,25,42,84,97,386,644,776],[7,25,42,84,97,386,648,800],[7,25,42,84,97,386,648,832],[7,25,42,97,148,324,386,648],[7,25,42,97,148,324,386,776],[7,25,42,97,148,324,386,592],[7,25,42,97,148,386,580,648],[7,25,42,97,148,386,580,776],[7,25,42,97,148,336,386,580],[7,25,42,97,148,386,580,784],[7,25,42,97,148,386,580,672],[7,25,42,97,148,386,580,800],[7,25,42,97,148,386,592,772],[7,25,42,97,148,386,648,800],[7,25,42,97,148,386,648,832],[7,25,42,97,148,386,672,776],[7,25,42,97,148,386,704,776],[7,25,42,97,148,336,386,672],[7,25,42,97,148,336,386,800]]

private def b29 : Array (List Nat) := #[[7,25,42,97,148,336,386,704],[7,25,42,97,148,386,592,800],[7,25,42,97,148,386,704,784],[7,25,42,97,148,386,672,832],[7,25,42,97,148,386,704,800],[7,25,42,97,208,386,532,800],[7,25,42,97,208,386,532,832],[7,25,42,97,386,532,672,832],[7,25,42,97,208,386,644,784],[7,25,42,97,148,324,592,896],[7,25,42,97,148,324,704,784],[7,25,97,138,148,290,324,552],[7,25,97,138,148,290,324,584],[7,25,97,138,148,290,552,580],[7,25,97,138,148,290,328,580],[7,25,97,138,148,290,580,776],[7,25,97,138,148,290,580,672],[7,25,97,138,148,290,580,896],[7,25,97,138,148,290,448,560],[7,25,97,138,148,290,560,896],[7,25,97,138,148,290,592,896],[7,25,97,138,148,290,704,784],[7,25,97,138,196,276,290,552],[7,25,97,138,196,276,290,328]]

private def b30 : Array (List Nat) := #[[7,25,97,138,196,276,290,584],[7,25,97,138,276,290,552,580],[7,25,97,138,276,290,328,580],[7,25,97,138,276,290,580,776],[7,25,97,138,176,276,290,580],[7,25,97,138,276,290,580,656],[7,25,97,138,276,290,580,896],[7,25,97,138,276,290,552,704],[7,25,97,138,276,290,584,672],[7,25,97,138,276,290,448,584],[7,25,97,138,276,290,584,896],[7,25,97,138,276,290,704,776],[7,25,97,138,208,276,290,896],[7,25,97,138,276,290,592,896],[7,25,97,138,276,290,656,832],[7,25,97,138,290,532,704,776],[7,25,97,138,290,336,532,896],[7,25,97,138,290,400,532,704],[7,25,97,138,290,400,532,832],[7,25,97,138,208,292,672,770],[7,25,42,52,76,82,97,385,642],[7,25,42,76,82,97,148,385,642],[7,25,42,76,82,97,276,385,642],[7,25,42,76,82,97,385,642,772]]

private def b31 : Array (List Nat) := #[[7,25,42,76,82,97,385,642,776],[7,25,42,76,82,97,176,385,642],[7,25,42,76,82,97,304,385,642],[7,25,42,76,82,97,385,642,784],[7,25,42,82,97,140,276,385,642],[7,25,42,82,97,140,385,532,642],[7,25,42,82,97,140,324,385,642],[7,25,42,82,97,140,385,642,772],[7,25,42,82,97,140,328,385,642],[7,25,42,82,97,140,385,642,776],[7,25,42,82,97,140,176,385,642],[7,25,42,82,97,140,304,385,642],[7,25,42,82,97,140,385,642,784],[7,25,42,82,97,140,385,642,832],[7,25,42,82,97,268,385,532,642],[7,25,42,82,97,268,385,580,642],[7,25,42,82,97,200,268,385,642],[7,25,42,82,97,268,385,584,642],[7,25,42,82,97,176,268,385,642],[7,25,42,82,97,268,304,385,642],[7,25,42,82,97,268,385,560,642],[7,25,42,82,97,268,385,642,784],[7,25,42,82,97,268,385,642,800],[7,25,42,82,97,268,385,642,832]]

private def b32 : Array (List Nat) := #[[7,25,42,82,97,200,385,642,772],[7,25,42,82,97,328,385,642,772],[7,25,42,82,97,200,385,642,776],[7,25,42,82,97,176,200,385,642],[7,25,42,82,97,200,304,385,642],[7,25,42,82,97,200,385,642,784],[7,25,42,82,97,304,328,385,642],[7,25,42,82,97,328,385,560,642],[7,25,42,82,97,328,385,642,784],[7,25,42,76,82,97,148,292,385],[7,25,42,76,82,97,148,385,548],[7,25,42,76,82,97,148,385,772],[7,25,42,76,82,97,148,385,672],[7,25,42,76,82,97,148,385,800],[7,25,42,76,82,97,385,532,672],[7,25,42,76,82,97,385,644,784],[7,25,42,82,97,140,276,328,385],[7,25,42,82,97,140,276,385,584],[7,25,42,82,97,140,276,385,672],[7,25,42,82,97,140,276,385,800],[7,25,42,82,97,140,292,385,532],[7,25,42,82,97,140,324,385,532],[7,25,42,82,97,140,328,385,532],[7,25,42,82,97,140,385,532,584]]

private def b33 : Array (List Nat) := #[[7,25,42,82,97,140,385,532,776],[7,25,42,82,97,140,176,385,532],[7,25,42,82,97,140,304,385,532],[7,25,42,82,97,140,385,532,672],[7,25,42,82,97,140,385,532,800],[7,25,42,82,97,140,385,532,704],[7,25,42,82,97,140,385,532,832],[7,25,42,82,97,140,292,328,385],[7,25,42,82,97,140,292,385,584],[7,25,42,82,97,140,292,385,776],[7,25,42,82,97,140,292,385,656],[7,25,42,82,97,140,292,385,784],[7,25,42,82,97,140,328,385,548],[7,25,42,82,97,140,385,548,584],[7,25,42,82,97,140,385,548,776],[7,25,42,82,97,140,176,385,548],[7,25,42,82,97,140,304,385,548],[7,25,42,82,97,140,385,548,656],[7,25,42,82,97,140,385,548,784],[7,25,42,82,97,140,385,548,704],[7,25,42,82,97,140,385,548,832],[7,25,42,82,97,140,324,385,776],[7,25,42,82,97,140,176,324,385],[7,25,42,82,97,140,324,385,560]]

private def b34 : Array (List Nat) := #[[7,25,42,82,97,140,324,385,656],[7,25,42,82,97,140,324,385,784],[7,25,42,82,97,140,385,580,776],[7,25,42,82,97,140,176,385,580],[7,25,42,82,97,140,304,385,580],[7,25,42,82,97,140,385,560,580],[7,25,42,82,97,140,385,580,656],[7,25,42,82,97,140,385,580,784],[7,25,42,82,97,140,385,580,672],[7,25,42,82,97,140,385,580,800],[7,25,42,82,97,140,328,385,772],[7,25,42,82,97,140,385,584,772],[7,25,42,82,97,140,176,385,772],[7,25,42,82,97,140,304,385,772],[7,25,42,82,97,140,385,560,772],[7,25,42,82,97,140,385,656,772],[7,25,42,82,97,140,385,672,772],[7,25,42,82,97,140,385,704,772],[7,25,42,82,97,140,176,328,385],[7,25,42,82,97,140,328,385,560],[7,25,42,82,97,140,328,385,656],[7,25,42,82,97,140,328,385,672],[7,25,42,82,97,140,176,385,584],[7,25,42,82,97,140,304,385,584]]

private def b35 : Array (List Nat) := #[[7,25,42,82,97,140,385,584,656],[7,25,42,82,97,140,385,584,784],[7,25,42,82,97,140,385,584,672],[7,25,42,82,97,140,385,584,800],[7,25,42,82,97,140,176,385,776],[7,25,42,82,97,140,304,385,776],[7,25,42,82,97,140,385,560,776],[7,25,42,82,97,140,385,656,776],[7,25,42,82,97,140,385,672,776],[7,25,42,82,97,140,385,704,776],[7,25,42,82,97,140,176,385,704],[7,25,42,82,97,140,176,385,832],[7,25,42,82,97,140,304,385,704],[7,25,42,82,97,140,304,385,832],[7,25,42,82,97,140,385,560,704],[7,25,42,82,97,140,385,560,832],[7,25,42,82,97,140,385,656,800],[7,25,42,82,97,140,385,656,832],[7,25,42,82,97,140,385,672,784],[7,25,42,82,97,140,385,704,784],[7,25,42,82,97,140,385,672,832],[7,25,42,82,97,140,385,704,800],[7,25,42,82,97,200,304,385,524],[7,25,42,82,97,200,385,524,784]]

private def b36 : Array (List Nat) := #[[7,25,42,82,97,200,385,524,800],[7,25,42,82,97,176,385,524,704],[7,25,42,82,97,176,385,524,832],[7,25,42,82,97,385,524,560,704],[7,25,42,82,97,385,524,656,800],[7,25,42,82,97,385,524,656,832],[7,25,42,82,97,385,524,672,832],[7,25,42,82,97,200,304,385,644],[7,25,42,82,97,200,385,560,644],[7,25,42,82,97,200,385,644,784],[7,25,42,82,97,304,328,385,644],[7,25,42,82,97,328,385,560,644],[7,25,42,82,97,328,385,644,784],[7,25,42,82,97,385,560,584,644],[7,25,42,82,97,385,584,644,784],[7,25,42,82,97,200,385,656,800],[7,25,42,82,97,385,584,656,800],[7,25,42,84,97,146,268,322,385],[7,25,42,97,146,268,322,385,532],[7,25,42,97,146,200,268,322,385],[7,25,42,97,146,268,322,385,584],[7,25,42,97,146,268,322,385,560],[7,25,42,97,146,268,322,385,592],[7,25,42,97,146,200,322,385,524]]

private def b37 : Array (List Nat) := #[[7,25,42,97,146,304,322,385,524],[7,25,42,97,146,322,385,524,560],[7,25,42,97,146,322,385,524,592],[7,25,42,97,146,322,385,524,784],[7,25,42,97,146,322,385,524,704],[7,25,42,97,146,200,322,385,776],[7,25,42,97,146,200,304,322,385],[7,25,42,97,146,200,322,385,560],[7,25,42,97,146,322,385,560,584],[7,25,42,97,146,322,385,584,784],[7,25,42,97,146,322,385,584,672],[7,25,42,97,146,322,385,592,776],[7,25,42,84,97,146,268,385,578],[7,25,42,97,146,268,385,532,578],[7,25,42,97,146,164,268,385,578],[7,25,42,97,146,196,268,385,578],[7,25,42,97,146,268,385,578,644],[7,25,42,97,146,268,385,578,648],[7,25,42,97,146,268,304,385,578],[7,25,42,97,146,268,385,560,578],[7,25,42,97,146,268,336,385,578],[7,25,42,97,146,268,385,578,784],[7,25,42,97,146,268,385,578,672],[7,25,42,97,146,268,385,578,800]]

private def b38 : Array (List Nat) := #[[7,25,42,84,97,146,164,385,578],[7,25,42,84,97,146,292,385,578],[7,25,42,84,97,146,385,578,772],[7,25,42,84,97,146,328,385,578],[7,25,42,84,97,146,385,578,648],[7,25,42,84,97,146,385,578,776],[7,25,42,84,97,146,385,578,672],[7,25,42,84,97,146,385,578,800],[7,25,42,97,146,292,385,532,578],[7,25,42,97,146,324,385,532,578],[7,25,42,97,146,200,385,532,578],[7,25,42,97,146,328,385,532,578],[7,25,42,97,146,385,532,578,648],[7,25,42,97,146,385,532,578,776],[7,25,42,97,146,336,385,532,578],[7,25,42,97,146,385,532,578,672],[7,25,42,97,146,385,532,578,800],[7,25,42,97,146,196,385,578,772],[7,25,42,97,146,196,328,385,578],[7,25,42,97,146,196,385,578,776],[7,25,42,97,146,196,304,385,578],[7,25,42,97,146,196,336,385,578],[7,25,42,97,146,196,385,578,784],[7,25,42,97,146,324,385,578,644]]

private def b39 : Array (List Nat) := #[[7,25,42,97,146,324,385,578,648],[7,25,42,97,146,324,385,578,776],[7,25,42,97,146,304,324,385,578],[7,25,42,97,146,324,385,560,578],[7,25,42,97,146,324,385,578,784],[7,25,42,97,146,324,385,578,672],[7,25,42,97,146,324,385,578,800],[7,25,42,97,146,200,385,578,772],[7,25,42,97,146,328,385,578,772],[7,25,42,97,146,304,385,578,772],[7,25,42,97,146,336,385,578,772],[7,25,42,97,146,200,304,385,578],[7,25,42,97,146,200,385,578,784],[7,25,42,97,146,328,385,560,578],[7,25,42,97,146,328,385,578,784],[7,25,42,97,146,328,385,578,672],[7,25,42,97,146,328,385,578,800],[7,25,42,97,146,304,385,578,776],[7,25,42,97,146,336,385,578,776],[7,25,42,97,146,336,385,578,672],[7,25,42,97,146,336,385,578,800],[7,25,42,84,97,146,268,385,672],[7,25,42,97,146,268,385,532,672],[7,25,42,97,146,268,385,532,704]]

private def b40 : Array (List Nat) := #[[7,25,42,97,146,164,268,336,385],[7,25,42,97,146,164,268,385,592],[7,25,42,97,146,164,268,385,784],[7,25,42,97,146,268,336,385,548],[7,25,42,97,146,268,385,548,592],[7,25,42,97,146,268,385,548,784],[7,25,42,97,146,268,385,548,704],[7,25,42,97,146,268,385,548,832],[7,25,42,97,146,196,268,385,592],[7,25,42,97,146,196,268,385,784],[7,25,42,97,146,268,385,580,784],[7,25,42,97,146,268,385,580,672],[7,25,42,97,146,268,385,580,800],[7,25,42,97,146,268,385,644,784],[7,25,42,97,146,268,385,644,800],[7,25,42,97,146,268,385,644,832],[7,25,42,97,146,268,385,672,832],[7,25,42,97,146,164,336,385,524],[7,25,42,97,146,164,385,524,592],[7,25,42,97,146,164,385,524,784],[7,25,42,97,146,164,385,524,832],[7,25,42,97,146,292,336,385,524],[7,25,42,97,146,292,385,524,592],[7,25,42,97,146,292,385,524,784]]

private def b41 : Array (List Nat) := #[[7,25,42,97,146,292,385,524,704],[7,25,42,97,146,292,385,524,832],[7,25,42,97,146,196,304,385,524],[7,25,42,97,146,196,385,524,560],[7,25,42,97,146,196,336,385,524],[7,25,42,97,146,196,385,524,592],[7,25,42,97,146,196,385,524,784],[7,25,42,97,146,196,385,524,800],[7,25,42,97,146,196,385,524,832],[7,25,42,97,146,304,324,385,524],[7,25,42,97,146,324,385,524,560],[7,25,42,97,146,324,385,524,592],[7,25,42,97,146,324,385,524,784],[7,25,42,97,146,324,385,524,672],[7,25,42,97,146,324,385,524,800],[7,25,42,97,146,324,385,524,704],[7,25,42,97,146,304,385,524,704],[7,25,42,97,146,304,385,524,832],[7,25,42,97,146,385,524,560,704],[7,25,42,97,146,385,524,560,832],[7,25,42,97,146,336,385,524,672],[7,25,42,97,146,336,385,524,800],[7,25,42,97,146,336,385,524,704],[7,25,42,97,146,385,524,592,672]]

private def b42 : Array (List Nat) := #[[7,25,42,97,146,385,524,592,800],[7,25,42,97,146,385,524,672,784],[7,25,42,97,146,385,524,704,784],[7,25,42,97,146,385,524,672,832],[7,25,42,97,146,385,524,704,800],[7,25,42,97,146,164,328,385,784],[7,25,42,97,146,164,385,584,784],[7,25,42,97,146,164,385,592,776],[7,25,42,97,146,292,385,584,644],[7,25,42,97,146,292,385,644,776],[7,25,42,97,146,292,336,385,644],[7,25,42,97,146,292,385,592,644],[7,25,42,97,146,292,385,644,784],[7,25,42,97,146,292,385,644,832],[7,25,42,97,146,292,385,584,784],[7,25,42,97,146,292,385,592,648],[7,25,42,97,146,292,385,648,784],[7,25,42,97,146,292,385,648,832],[7,25,42,97,146,292,385,592,776],[7,25,42,97,146,292,385,704,776],[7,25,42,97,146,292,385,704,784],[7,25,42,97,146,324,385,548,584],[7,25,42,97,146,324,385,548,648],[7,25,42,97,146,324,385,548,776]]

private def b43 : Array (List Nat) := #[[7,25,42,97,146,324,385,548,592],[7,25,42,97,146,324,385,548,784],[7,25,42,97,146,324,385,548,704],[7,25,42,97,146,385,548,584,784],[7,25,42,97,146,385,548,592,648],[7,25,42,97,146,385,548,648,784],[7,25,42,97,146,385,548,648,832],[7,25,42,97,146,385,548,592,776],[7,25,42,97,146,385,548,704,776],[7,25,42,97,146,385,548,704,784],[7,25,42,97,146,324,385,560,584],[7,25,42,97,146,324,385,584,784],[7,25,42,97,146,324,385,584,672],[7,25,42,97,146,324,385,584,800],[7,25,42,97,146,324,385,560,648],[7,25,42,97,146,324,385,592,648],[7,25,42,97,146,324,385,648,800],[7,25,42,97,146,324,385,592,776],[7,25,42,97,146,324,385,672,776],[7,25,42,97,146,324,385,704,776],[7,25,42,97,146,324,385,704,800],[7,25,42,97,146,385,560,580,648],[7,25,42,97,146,385,580,648,784],[7,25,42,97,146,385,580,648,800]]

private def b44 : Array (List Nat) := #[[7,25,42,97,146,385,560,580,776],[7,25,42,97,146,385,580,672,776],[7,25,42,97,146,385,580,672,784],[7,25,42,97,146,385,584,672,784],[7,25,42,97,146,385,560,648,832],[7,25,42,97,146,385,592,648,800],[7,25,42,97,146,385,592,672,776],[7,25,42,84,97,385,524,530,672],[7,25,42,97,148,385,524,530,672],[7,25,42,97,148,385,524,530,800],[7,25,42,97,148,385,524,530,832],[7,25,42,97,196,385,524,530,672],[7,25,42,97,196,385,524,530,800],[7,25,42,97,196,385,524,530,832],[7,25,42,97,385,524,530,672,832],[7,25,42,84,97,385,530,548,584],[7,25,42,84,97,385,530,548,648],[7,25,42,84,97,385,530,644,776],[7,25,42,84,97,385,530,644,800],[7,25,42,84,97,385,530,644,832],[7,25,42,84,97,385,530,672,832],[7,25,42,97,148,385,530,548,584],[7,25,42,97,148,385,530,548,648],[7,25,42,97,148,385,530,548,776]]

private def b45 : Array (List Nat) := #[[7,25,42,97,148,385,530,548,704],[7,25,42,97,148,385,530,548,832],[7,25,42,97,148,385,530,580,776],[7,25,42,97,148,385,530,580,672],[7,25,42,97,148,385,530,580,800],[7,25,42,97,148,385,530,584,772],[7,25,42,97,148,385,530,672,772],[7,25,42,97,148,385,530,704,772],[7,25,42,97,148,385,530,672,832],[7,25,42,97,148,385,530,704,800],[7,25,42,97,208,385,530,548,648],[7,25,42,97,336,385,530,548,648],[7,25,42,97,385,530,548,648,832],[7,25,42,97,208,385,530,548,832],[7,25,42,97,196,385,530,648,772],[7,25,42,97,196,385,530,648,800],[7,25,42,97,196,385,530,648,832],[7,25,42,97,196,385,530,672,776],[7,25,42,97,208,385,530,580,648],[7,25,42,97,336,385,530,580,648],[7,25,42,97,385,530,580,648,800],[7,25,42,97,208,385,530,580,672],[7,25,42,97,208,385,530,580,800],[7,25,42,97,208,385,530,644,776]]

private def b46 : Array (List Nat) := #[[7,25,42,97,336,385,530,644,776],[7,25,42,97,208,385,530,644,800],[7,25,42,97,336,385,530,644,800],[7,25,42,97,276,385,580,642,800],[7,25,42,97,276,385,592,642,800],[7,25,42,76,82,97,388,656,800],[7,25,42,82,97,140,276,416,704],[7,25,42,82,97,140,276,416,832],[7,25,42,82,97,140,276,672,832],[7,25,42,82,97,140,276,704,800],[7,25,42,82,97,140,176,324,896],[7,25,42,82,97,140,324,560,896],[7,25,42,82,97,140,324,400,672],[7,25,42,82,97,140,324,656,800],[7,25,42,82,97,140,304,448,772],[7,25,42,82,97,140,304,704,772],[7,25,42,82,97,140,400,672,772],[7,25,42,82,97,140,400,704,772],[7,25,42,82,97,140,400,672,832],[7,25,42,82,97,140,400,704,800],[7,25,42,84,97,146,268,416,704],[7,25,42,84,97,146,268,672,832],[7,25,42,97,146,268,416,532,704],[7,25,42,97,146,268,448,532,672]]

private def b47 : Array (List Nat) := #[[7,25,42,97,146,268,532,672,832],[7,25,42,97,146,196,268,336,416],[7,25,42,97,146,196,268,336,672],[7,25,42,97,146,196,268,336,896],[7,25,42,97,146,196,268,592,672],[7,25,42,97,146,196,268,592,800],[7,25,42,97,146,196,268,592,896],[7,25,42,97,146,268,580,672,784],[7,25,42,97,146,268,448,580,784],[7,25,42,97,146,268,448,580,800],[7,25,42,84,97,146,164,328,896],[7,25,42,84,97,146,292,584,896],[7,25,42,84,97,146,292,392,704],[7,25,42,84,97,146,292,392,832],[7,25,42,84,97,146,292,648,832],[7,25,42,84,97,146,292,704,776],[7,25,42,84,97,146,388,648,800],[7,25,42,84,97,146,388,672,776],[7,25,42,84,97,146,388,704,776],[7,25,42,84,97,146,388,672,832],[7,25,42,84,97,146,388,704,800],[7,25,42,84,97,146,416,704,772],[7,25,42,97,146,276,328,548,704],[7,25,42,97,146,276,328,548,896]]

private def b48 : Array (List Nat) := #[[7,25,42,97,146,276,448,548,776],[7,25,42,97,146,196,276,328,416],[7,25,42,97,146,196,276,328,672],[7,25,42,97,146,196,276,328,800],[7,25,42,97,146,196,276,328,896],[7,25,42,97,146,196,276,584,800],[7,25,42,97,146,196,276,584,896],[7,25,42,97,146,196,276,672,776],[7,25,42,97,146,196,276,672,832],[7,25,42,97,146,276,580,648,800],[7,25,42,97,146,276,416,580,776],[7,25,42,97,146,276,580,672,776],[7,25,42,97,146,276,448,580,776],[7,25,42,97,146,276,448,580,672],[7,25,42,97,146,276,448,580,800],[7,25,42,97,146,276,584,644,800],[7,25,42,97,146,276,416,704,776],[7,25,42,97,146,276,448,672,776],[7,25,42,97,146,196,336,672,772],[7,25,42,97,146,196,336,416,776],[7,25,42,97,146,196,336,672,776],[7,25,42,97,146,324,592,644,776],[7,25,42,97,146,324,416,592,644],[7,25,42,97,146,324,592,644,800]]

private def b49 : Array (List Nat) := #[[7,25,42,97,146,324,416,592,776],[7,25,42,97,146,324,592,672,776],[7,25,42,97,146,324,416,704,776],[7,25,42,97,148,324,386,592,648],[7,25,42,97,148,324,386,648,800],[7,25,42,97,148,324,386,592,776],[7,25,42,97,148,324,386,672,776],[7,25,42,97,148,336,386,580,648],[7,25,42,97,148,386,580,648,800],[7,25,42,97,148,336,386,580,776],[7,25,42,97,148,386,580,672,776],[7,25,97,138,148,290,324,552,592],[7,25,97,138,148,290,324,552,784],[7,25,97,138,148,290,324,560,584],[7,25,97,138,148,290,324,584,784],[7,25,97,138,148,290,336,552,580],[7,25,97,138,148,290,552,580,784],[7,25,97,138,148,290,328,560,580],[7,25,97,138,148,290,328,580,784],[7,25,97,138,176,196,276,290,328],[7,25,97,138,196,276,290,328,560],[7,25,97,138,208,276,290,552,580],[7,25,97,138,276,290,448,552,580],[7,25,97,138,276,290,328,580,656]]

private def b50 : Array (List Nat) := #[[7,25,42,52,76,82,97,385,642,772],[7,25,42,52,76,82,97,385,642,776],[7,25,42,76,82,97,148,292,385,642],[7,25,42,76,82,97,148,385,642,772],[7,25,42,76,82,97,148,385,642,776],[7,25,42,76,82,97,148,304,385,642],[7,25,42,76,82,97,148,385,642,784],[7,25,42,76,82,97,148,385,642,800],[7,25,42,76,82,97,276,385,548,642],[7,25,42,76,82,97,176,276,385,642],[7,25,42,76,82,97,276,385,560,642],[7,25,42,76,82,97,276,385,642,800],[7,25,42,76,82,97,276,385,642,832],[7,25,42,76,82,97,176,385,642,772],[7,25,42,76,82,97,304,385,642,772],[7,25,42,76,82,97,176,385,642,784],[7,25,42,82,97,140,276,385,548,642],[7,25,42,82,97,140,276,385,580,642],[7,25,42,82,97,140,276,328,385,642],[7,25,42,82,97,140,276,385,584,642],[7,25,42,82,97,140,276,385,642,776],[7,25,42,82,97,140,176,276,385,642],[7,25,42,82,97,140,276,385,560,642],[7,25,42,82,97,140,276,385,642,800]]

private def b51 : Array (List Nat) := #[[7,25,42,82,97,140,276,385,642,832],[7,25,42,82,97,140,292,385,532,642],[7,25,42,82,97,140,324,385,532,642],[7,25,42,82,97,140,328,385,532,642],[7,25,42,82,97,140,385,532,584,642],[7,25,42,82,97,140,385,532,642,776],[7,25,42,82,97,140,176,385,532,642],[7,25,42,82,97,140,304,385,532,642],[7,25,42,82,97,140,385,532,642,800],[7,25,42,82,97,140,385,532,642,832],[7,25,42,82,97,140,324,385,584,642],[7,25,42,82,97,140,324,385,642,776],[7,25,42,82,97,140,176,324,385,642],[7,25,42,82,97,140,304,324,385,642],[7,25,42,82,97,140,324,385,560,642],[7,25,42,82,97,140,324,385,642,784],[7,25,42,82,97,140,324,385,642,800],[7,25,42,82,97,140,328,385,642,772],[7,25,42,82,97,140,176,385,642,772],[7,25,42,82,97,140,304,385,642,772],[7,25,42,82,97,140,176,328,385,642],[7,25,42,82,97,140,304,328,385,642],[7,25,42,82,97,140,328,385,560,642],[7,25,42,82,97,140,328,385,642,784]]

private def b52 : Array (List Nat) := #[[7,25,42,82,97,140,328,385,642,800],[7,25,42,82,97,140,176,385,642,776],[7,25,42,82,97,140,304,385,642,776],[7,25,42,82,97,140,176,385,642,784],[7,25,42,82,97,140,176,385,642,832],[7,25,42,82,97,140,304,385,642,832],[7,25,42,82,97,200,268,385,532,642],[7,25,42,82,97,268,385,532,584,642],[7,25,42,82,97,176,268,385,532,642],[7,25,42,82,97,268,304,385,532,642],[7,25,42,82,97,268,385,532,642,800],[7,25,42,82,97,268,385,532,642,832],[7,25,42,82,97,200,268,385,580,642],[7,25,42,82,97,176,268,385,580,642],[7,25,42,82,97,268,304,385,580,642],[7,25,42,82,97,268,385,580,642,784],[7,25,42,82,97,268,385,580,642,800],[7,25,42,82,97,176,200,268,385,642],[7,25,42,82,97,200,268,304,385,642],[7,25,42,82,97,200,268,385,560,642],[7,25,42,82,97,200,268,385,642,784],[7,25,42,82,97,200,268,385,642,800],[7,25,42,82,97,176,268,385,584,642],[7,25,42,82,97,268,304,385,584,642]]

private def b53 : Array (List Nat) := #[[7,25,42,82,97,268,385,560,584,642],[7,25,42,82,97,268,385,584,642,784],[7,25,42,82,97,268,385,584,642,800],[7,25,42,82,97,176,268,385,642,784],[7,25,42,82,97,176,268,385,642,800],[7,25,42,82,97,176,268,385,642,832],[7,25,42,82,97,268,304,385,642,832],[7,25,42,82,97,268,385,560,642,832],[7,25,42,82,97,176,200,385,642,772],[7,25,42,82,97,200,304,385,642,772],[7,25,42,82,97,304,328,385,642,772],[7,25,42,82,97,328,385,560,642,772],[7,25,42,82,97,200,304,385,642,776],[7,25,42,76,82,97,148,385,672,772],[7,25,42,82,97,140,176,276,328,385],[7,25,42,82,97,140,276,328,385,560],[7,25,42,82,97,140,276,328,385,672],[7,25,42,82,97,140,276,385,584,656],[7,25,42,82,97,140,276,385,584,672],[7,25,42,82,97,140,276,385,584,800],[7,25,42,82,97,140,276,385,672,832],[7,25,42,82,97,140,276,385,704,800],[7,25,42,82,97,140,292,328,385,532],[7,25,42,82,97,140,292,385,532,584]]

private def b54 : Array (List Nat) := #[[7,25,42,82,97,140,292,385,532,776],[7,25,42,82,97,140,292,385,532,672],[7,25,42,82,97,140,292,385,532,704],[7,25,42,82,97,140,292,385,532,832],[7,25,42,82,97,140,324,385,532,776],[7,25,42,82,97,140,176,324,385,532],[7,25,42,82,97,140,304,324,385,532],[7,25,42,82,97,140,324,385,532,672],[7,25,42,82,97,140,324,385,532,800],[7,25,42,82,97,140,324,385,532,704],[7,25,42,82,97,140,176,328,385,532],[7,25,42,82,97,140,328,385,532,672],[7,25,42,82,97,140,328,385,532,800],[7,25,42,82,97,140,304,385,532,584],[7,25,42,82,97,140,385,532,584,672],[7,25,42,82,97,140,385,532,584,800],[7,25,42,82,97,140,176,385,532,776],[7,25,42,82,97,140,304,385,532,776],[7,25,42,82,97,140,385,532,672,776],[7,25,42,82,97,140,385,532,704,776],[7,25,42,82,97,140,176,385,532,832],[7,25,42,82,97,140,304,385,532,704],[7,25,42,82,97,140,304,385,532,832],[7,25,42,82,97,140,385,532,672,832]]

private def b55 : Array (List Nat) := #[[7,25,42,82,97,140,385,532,704,800],[7,25,42,82,97,140,176,292,328,385],[7,25,42,82,97,140,292,328,385,560],[7,25,42,82,97,140,292,328,385,656],[7,25,42,82,97,140,292,328,385,672],[7,25,42,82,97,140,292,385,584,656],[7,25,42,82,97,140,292,385,584,784],[7,25,42,82,97,140,292,385,584,672],[7,25,42,82,97,140,292,385,656,776],[7,25,42,82,97,140,292,385,704,776],[7,25,42,82,97,140,292,385,656,832],[7,25,42,82,97,140,292,385,704,784],[7,25,42,82,97,140,176,328,385,548],[7,25,42,82,97,140,328,385,548,656],[7,25,42,82,97,140,304,385,548,584],[7,25,42,82,97,140,385,548,584,656],[7,25,42,82,97,140,385,548,584,784],[7,25,42,82,97,140,176,385,548,776],[7,25,42,82,97,140,304,385,548,776],[7,25,42,82,97,140,385,548,656,776],[7,25,42,82,97,140,385,548,704,776],[7,25,42,82,97,140,176,385,548,832],[7,25,42,82,97,140,304,385,548,704],[7,25,42,82,97,140,385,548,656,832]]

private def b56 : Array (List Nat) := #[[7,25,42,82,97,140,385,548,704,784],[7,25,42,82,97,140,176,324,385,776],[7,25,42,82,97,140,304,324,385,776],[7,25,42,82,97,140,324,385,560,776],[7,25,42,82,97,140,324,385,672,776],[7,25,42,82,97,140,324,385,704,776],[7,25,42,82,97,140,324,385,656,800],[7,25,42,82,97,140,324,385,672,784],[7,25,42,82,97,140,176,385,580,776],[7,25,42,82,97,140,304,385,580,776],[7,25,42,82,97,140,385,560,580,776],[7,25,42,82,97,140,385,580,656,776],[7,25,42,82,97,140,385,580,672,776],[7,25,42,82,97,140,304,385,580,656],[7,25,42,82,97,140,304,385,580,672],[7,25,42,82,97,140,385,580,656,800],[7,25,42,82,97,140,385,580,672,784],[7,25,42,82,97,140,176,328,385,772],[7,25,42,82,97,140,328,385,560,772],[7,25,42,82,97,140,328,385,656,772],[7,25,42,82,97,140,328,385,672,772],[7,25,42,82,97,140,176,385,584,772],[7,25,42,82,97,140,304,385,584,772],[7,25,42,82,97,140,385,584,656,772]]

private def b57 : Array (List Nat) := #[[7,25,42,82,97,140,385,584,672,772],[7,25,42,82,97,140,176,385,704,772],[7,25,42,82,97,140,304,385,704,772],[7,25,42,82,97,140,385,560,704,772],[7,25,42,82,97,140,304,385,584,656],[7,25,42,82,97,140,304,385,584,672],[7,25,42,82,97,140,176,385,704,776],[7,25,42,82,97,140,304,385,704,776],[7,25,42,82,97,140,385,560,704,776],[7,25,42,84,97,146,164,268,322,385],[7,25,42,84,97,146,268,322,385,548],[7,25,42,84,97,146,200,268,322,385],[7,25,42,84,97,146,268,322,385,584],[7,25,42,84,97,146,268,322,385,648],[7,25,42,84,97,146,268,322,385,672],[7,25,42,97,146,200,268,322,385,532],[7,25,42,97,146,268,322,385,532,584],[7,25,42,97,146,268,322,385,532,648],[7,25,42,97,146,268,304,322,385,532],[7,25,42,97,146,268,322,385,532,672],[7,25,42,97,146,268,322,385,532,800],[7,25,42,97,146,268,322,385,532,704],[7,25,42,97,146,268,322,385,584,784],[7,25,42,97,146,268,322,385,584,672]]

private def b58 : Array (List Nat) := #[[7,25,42,97,146,268,322,385,560,704],[7,25,42,97,146,268,322,385,592,672],[7,25,42,97,146,200,304,322,385,524],[7,25,42,97,146,200,322,385,524,560],[7,25,42,97,146,200,322,385,524,592],[7,25,42,97,146,200,322,385,524,784],[7,25,42,97,146,304,322,385,524,592],[7,25,42,97,146,304,322,385,524,704],[7,25,42,97,146,322,385,524,560,704],[7,25,42,97,146,322,385,524,592,672],[7,25,42,97,146,322,385,524,592,800],[7,25,42,97,146,322,385,524,704,784],[7,25,42,97,146,200,304,322,385,776],[7,25,42,97,146,200,322,385,560,776],[7,25,42,97,146,322,385,584,672,784],[7,25,42,97,146,322,385,592,672,776],[7,25,42,84,97,146,268,385,578,648],[7,25,42,84,97,146,268,385,578,672],[7,25,42,84,97,146,268,385,578,800],[7,25,42,97,146,164,268,385,532,578],[7,25,42,97,146,268,385,532,578,648],[7,25,42,97,146,268,304,385,532,578],[7,25,42,97,146,268,336,385,532,578],[7,25,42,97,146,268,385,532,578,672]]

private def b59 : Array (List Nat) := #[[7,25,42,97,146,268,385,532,578,800],[7,25,42,97,146,164,268,336,385,578],[7,25,42,97,146,164,268,385,578,784],[7,25,42,97,146,196,268,385,578,648],[7,25,42,97,146,196,268,304,385,578],[7,25,42,97,146,196,268,385,560,578],[7,25,42,97,146,196,268,336,385,578],[7,25,42,97,146,196,268,385,578,784],[7,25,42,97,146,196,268,385,578,672],[7,25,42,97,146,196,268,385,578,800],[7,25,42,97,146,268,304,385,578,644],[7,25,42,97,146,268,385,560,578,644],[7,25,42,97,146,268,336,385,578,644],[7,25,42,97,146,268,385,578,644,784],[7,25,42,97,146,268,385,578,644,800],[7,25,42,97,146,268,336,385,578,648],[7,25,42,97,146,268,385,578,648,800],[7,25,42,97,146,268,304,385,578,672],[7,25,42,97,146,268,336,385,578,672],[7,25,42,97,146,268,336,385,578,800],[7,25,42,97,146,268,385,578,672,784],[7,25,42,84,97,146,164,328,385,578],[7,25,42,84,97,146,164,385,578,776],[7,25,42,84,97,146,292,385,578,648]]

private def b60 : Array (List Nat) := #[[7,25,42,84,97,146,292,385,578,776],[7,25,42,84,97,146,328,385,578,772],[7,25,42,84,97,146,385,578,648,772],[7,25,42,84,97,146,385,578,672,772],[7,25,42,84,97,146,385,578,648,800],[7,25,42,84,97,146,385,578,672,776],[7,25,42,97,146,200,292,385,532,578],[7,25,42,97,146,292,328,385,532,578],[7,25,42,97,146,292,385,532,578,776],[7,25,42,97,146,292,336,385,532,578],[7,25,42,97,146,200,324,385,532,578],[7,25,42,97,146,324,385,532,578,648],[7,25,42,97,146,324,385,532,578,776],[7,25,42,97,146,324,385,532,578,672],[7,25,42,97,146,324,385,532,578,800],[7,25,42,97,146,200,385,532,578,800],[7,25,42,97,146,328,385,532,578,648],[7,25,42,97,146,328,385,532,578,672],[7,25,42,97,146,328,385,532,578,800],[7,25,42,97,146,385,532,578,648,800],[7,25,42,97,146,385,532,578,672,776],[7,25,42,97,146,336,385,532,578,800],[7,25,42,97,146,196,304,385,578,772],[7,25,42,97,146,196,328,385,578,648]]

private def b61 : Array (List Nat) := #[[7,25,42,97,146,196,328,385,578,784],[7,25,42,97,146,196,304,385,578,776],[7,25,42,97,146,196,336,385,578,776],[7,25,42,97,146,196,304,385,578,672],[7,25,42,97,146,324,385,578,644,776],[7,25,42,97,146,304,324,385,578,644],[7,25,42,97,146,324,385,578,644,784],[7,25,42,97,146,304,324,385,578,648],[7,25,42,97,146,324,385,578,648,784],[7,25,42,97,146,324,385,578,648,800],[7,25,42,97,146,324,385,560,578,776],[7,25,42,97,146,324,385,578,672,776],[7,25,42,97,146,324,385,578,672,784],[7,25,42,97,146,200,304,385,578,772],[7,25,42,97,146,328,385,560,578,772],[7,25,42,97,146,328,385,578,672,772],[7,25,42,97,146,336,385,578,672,772],[7,25,42,97,146,328,385,578,672,784],[7,25,42,97,146,336,385,578,672,776],[7,25,42,84,97,146,268,385,672,832],[7,25,42,97,146,268,385,532,672,832],[7,25,42,97,146,268,336,385,548,704],[7,25,42,97,146,268,385,548,704,784],[7,25,42,97,146,196,268,385,592,800]]

private def b62 : Array (List Nat) := #[[7,25,42,97,146,268,385,580,672,784],[7,25,42,97,146,292,336,385,524,704],[7,25,42,97,146,292,385,524,704,784],[7,25,42,97,146,196,304,385,524,832],[7,25,42,97,146,196,385,524,560,832],[7,25,42,97,146,196,336,385,524,800],[7,25,42,97,146,196,385,524,592,800],[7,25,42,97,146,324,385,524,560,704],[7,25,42,97,146,324,385,524,592,672],[7,25,42,97,146,324,385,524,592,800],[7,25,42,97,146,324,385,524,672,784],[7,25,42,97,146,324,385,524,704,784],[7,25,42,97,146,324,385,524,704,800],[7,25,42,97,146,336,385,524,704,800],[7,25,42,97,146,292,336,385,584,644],[7,25,42,97,146,292,385,584,644,784],[7,25,42,97,146,292,385,592,644,776],[7,25,42,97,146,324,385,548,584,784],[7,25,42,97,146,324,385,548,592,648],[7,25,42,97,146,324,385,548,648,784],[7,25,42,97,146,324,385,548,592,776],[7,25,42,97,146,324,385,548,704,776],[7,25,42,97,146,324,385,548,704,784],[7,25,42,97,146,324,385,584,672,784]]

private def b63 : Array (List Nat) := #[[7,25,42,97,146,324,385,592,648,800],[7,25,42,97,146,324,385,592,672,776],[7,25,42,84,97,385,524,530,672,832],[7,25,42,97,148,385,524,530,704,800],[7,25,42,97,196,385,524,530,672,832],[7,25,42,84,97,385,530,548,648,832],[7,25,42,97,148,385,530,548,704,776],[7,25,42,97,148,385,530,580,672,776],[7,25,42,97,148,385,530,584,672,772],[7,25,42,97,336,385,530,580,648,800],[7,25,42,97,146,268,448,580,672,784],[7,25,42,97,146,276,448,580,672,776],[7,25,42,97,146,276,448,584,644,800],[7,25,42,97,146,324,416,592,644,776],[7,25,42,97,148,324,386,592,648,800],[7,25,42,97,148,324,386,592,672,776],[7,25,42,97,148,336,386,580,672,776],[7,25,97,138,148,290,324,552,592,896],[7,25,97,138,148,290,324,552,704,784],[7,25,97,138,148,290,324,584,672,784],[7,25,42,76,82,97,148,292,385,642,776],[7,25,42,76,82,97,148,292,385,560,642],[7,25,42,76,82,97,148,292,385,642,784],[7,25,42,76,82,97,148,292,385,642,832]]

private def b64 : Array (List Nat) := #[[7,25,42,76,82,97,148,304,385,642,772],[7,25,42,76,82,97,148,385,560,642,776],[7,25,42,76,82,97,176,276,385,548,642],[7,25,42,76,82,97,276,385,548,642,832],[7,25,42,76,82,97,176,276,385,642,800],[7,25,42,82,97,140,276,328,385,548,642],[7,25,42,82,97,140,176,276,385,548,642],[7,25,42,82,97,140,276,385,548,642,832],[7,25,42,82,97,140,276,328,385,580,642],[7,25,42,82,97,140,276,385,580,642,776],[7,25,42,82,97,140,276,385,580,642,800],[7,25,42,82,97,140,176,276,328,385,642],[7,25,42,82,97,140,276,328,385,560,642],[7,25,42,82,97,140,276,328,385,642,800],[7,25,42,82,97,140,176,276,385,584,642],[7,25,42,82,97,140,276,385,584,642,800],[7,25,42,82,97,140,276,385,560,642,776],[7,25,42,82,97,140,176,276,385,642,832],[7,25,42,82,97,140,276,385,560,642,832],[7,25,42,82,97,140,292,328,385,532,642],[7,25,42,82,97,140,292,385,532,642,776],[7,25,42,82,97,140,176,292,385,532,642],[7,25,42,82,97,140,292,385,532,642,832],[7,25,42,82,97,140,324,385,532,584,642]]

private def b65 : Array (List Nat) := #[[7,25,42,82,97,140,324,385,532,642,776],[7,25,42,82,97,140,176,324,385,532,642],[7,25,42,82,97,140,304,324,385,532,642],[7,25,42,82,97,140,324,385,532,642,800],[7,25,42,82,97,140,176,328,385,532,642],[7,25,42,82,97,140,328,385,532,642,800],[7,25,42,82,97,140,176,385,532,584,642],[7,25,42,82,97,140,304,385,532,584,642],[7,25,42,82,97,140,385,532,584,642,800],[7,25,42,82,97,140,176,385,532,642,776],[7,25,42,82,97,140,304,385,532,642,776],[7,25,42,82,97,140,176,385,532,642,832],[7,25,42,82,97,140,304,385,532,642,832],[7,25,42,82,97,140,176,324,385,584,642],[7,25,42,82,97,140,304,324,385,584,642],[7,25,42,82,97,140,324,385,584,642,784],[7,25,42,82,97,140,324,385,584,642,800],[7,25,42,82,97,140,176,324,385,642,776],[7,25,42,82,97,140,304,324,385,642,776],[7,25,42,82,97,140,324,385,560,642,776],[7,25,42,82,97,140,176,324,385,642,784],[7,25,42,82,97,140,176,324,385,642,800],[7,25,42,82,97,140,176,328,385,642,772],[7,25,42,82,97,140,304,328,385,642,772]]

private def b66 : Array (List Nat) := #[[7,25,42,82,97,140,328,385,560,642,772],[7,25,42,82,97,140,176,328,385,642,784],[7,25,42,82,97,140,176,328,385,642,800],[7,25,42,82,97,200,268,304,385,532,642],[7,25,42,82,97,200,268,385,532,642,800],[7,25,42,82,97,176,268,385,532,584,642],[7,25,42,82,97,268,304,385,532,584,642],[7,25,42,82,97,268,385,532,584,642,800],[7,25,42,82,97,176,268,385,532,642,832],[7,25,42,82,97,268,304,385,532,642,832],[7,25,42,82,97,200,268,304,385,580,642],[7,25,42,82,97,200,268,385,580,642,784],[7,25,42,82,97,200,268,385,580,642,800],[7,25,42,82,97,176,268,385,580,642,784],[7,25,42,82,97,176,268,385,580,642,800],[7,25,42,82,97,176,268,385,584,642,784],[7,25,42,82,97,176,268,385,584,642,800],[7,25,42,82,97,140,276,385,584,656,800],[7,25,42,82,97,140,292,328,385,532,672],[7,25,42,82,97,140,292,385,532,584,672],[7,25,42,82,97,140,292,385,532,704,776],[7,25,42,82,97,140,292,385,532,672,832],[7,25,42,82,97,140,176,324,385,532,776],[7,25,42,82,97,140,304,324,385,532,776]]

private def b67 : Array (List Nat) := #[[7,25,42,82,97,140,324,385,532,672,776],[7,25,42,82,97,140,324,385,532,704,776],[7,25,42,82,97,140,176,324,385,532,704],[7,25,42,82,97,140,304,324,385,532,704],[7,25,42,82,97,140,324,385,532,704,800],[7,25,42,82,97,140,304,385,532,704,776],[7,25,42,82,97,140,292,385,584,672,784],[7,25,42,82,97,140,304,385,548,704,776],[7,25,42,82,97,140,324,385,560,704,776],[7,25,42,82,97,140,304,385,584,656,772],[7,25,42,82,97,140,304,385,584,672,772],[7,25,42,84,97,146,164,200,268,322,385],[7,25,42,84,97,146,164,268,322,385,584],[7,25,42,84,97,146,200,268,322,385,548],[7,25,42,84,97,146,268,322,385,548,584],[7,25,42,84,97,146,268,322,385,548,648],[7,25,42,84,97,146,268,304,322,385,548],[7,25,42,84,97,146,268,322,385,548,784],[7,25,42,84,97,146,268,322,385,584,672],[7,25,42,84,97,146,268,322,385,648,800],[7,25,42,97,146,200,268,322,385,532,672],[7,25,42,97,146,268,304,322,385,532,584],[7,25,42,97,146,268,322,385,532,584,672],[7,25,42,97,146,268,322,385,532,648,800]]

private def b68 : Array (List Nat) := #[[7,25,42,97,146,268,322,385,584,672,784],[7,25,42,97,146,200,304,322,385,524,592],[7,25,42,97,146,200,322,385,524,592,800],[7,25,42,84,97,146,268,385,578,648,800],[7,25,42,97,146,164,268,336,385,532,578],[7,25,42,97,146,268,385,532,578,648,800],[7,25,42,97,146,268,304,385,532,578,672],[7,25,42,97,146,268,336,385,532,578,672],[7,25,42,97,146,268,336,385,532,578,800],[7,25,42,97,146,196,268,336,385,578,648],[7,25,42,97,146,196,268,385,578,648,800],[7,25,42,97,146,196,268,304,385,578,672],[7,25,42,97,146,196,268,385,578,672,784],[7,25,42,97,146,268,336,385,578,644,800],[7,25,42,84,97,146,328,385,578,672,772],[7,25,42,97,146,292,328,385,532,578,648],[7,25,42,97,146,292,336,385,532,578,776],[7,25,42,97,146,324,385,532,578,648,800],[7,25,42,97,146,324,385,532,578,672,776],[7,25,42,76,82,97,148,292,385,560,642,776],[7,25,42,76,82,97,148,292,385,560,642,832],[7,25,42,76,82,97,176,276,385,548,642,832],[7,25,42,82,97,140,176,276,328,385,548,642],[7,25,42,82,97,140,176,276,385,548,642,832]]

private def b69 : Array (List Nat) := #[[7,25,42,82,97,140,176,276,328,385,580,642],[7,25,42,82,97,140,276,328,385,560,580,642],[7,25,42,82,97,140,276,328,385,580,642,800],[7,25,42,82,97,140,276,385,560,580,642,776],[7,25,42,82,97,140,176,292,328,385,532,642],[7,25,42,82,97,140,176,292,385,532,642,776],[7,25,42,82,97,140,176,292,385,532,642,832],[7,25,42,82,97,140,176,324,385,532,584,642],[7,25,42,82,97,140,304,324,385,532,584,642],[7,25,42,82,97,140,324,385,532,584,642,800],[7,25,42,82,97,140,176,324,385,532,642,776],[7,25,42,82,97,140,304,324,385,532,642,776],[7,25,42,82,97,140,176,324,385,584,642,784],[7,25,42,82,97,140,176,324,385,584,642,800],[7,25,42,82,97,140,176,324,385,532,704,776],[7,25,42,82,97,140,304,324,385,532,704,776],[7,25,42,84,97,146,164,200,268,304,322,385],[7,25,42,84,97,146,164,200,268,322,385,560],[7,25,42,84,97,146,200,268,322,385,548,784],[7,25,42,84,97,146,268,304,322,385,548,584],[7,25,42,97,146,268,304,322,385,532,584,672],[7,25,42,97,146,164,268,336,385,532,578,800],[7,25,42,97,146,292,336,385,532,578,672,776],[7,25,42,82,97,140,176,276,328,385,580,642,800]]

private def b70 : Array (List Nat) := #[[7,25,42,82,97,140,176,324,385,532,584,642,800]]

private def blocks : Array (List Nat) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39 ++ b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59 ++ b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70

private def d0 : Array Row := #[
row (b0[0]!) [572023273197585,564341690664972,554327738401,703963468957716,584451231768,844571027226630,618517252101,565428300644361,567338405891,309372993546] 283716504744875761865946998072790471817976777995634384087598668638005229832728427331375100779405088268758189726334569974771018059177724868535397367160480325008897969539689281973104504911110092261151289721940347083055405470680221832956483339423168973982691218170830486736459657569036307857750530943439614311253370840970928744541710676991983570669659146670071961503191802536999097833635650883603634589080641970108934475709413102935933977206525647928332729836195029792036461979407650234878091388915839054143254544900970939553485773350190713359396258942190236812825135850483013307692332377818113065723769903288056310966841557568773042359035472368196615251889577724350740412182093373406639899950613313976548779497185196248530620952931536215304929963106022610106572568555721796277473764659891289406877947583587054447100763478854937346049,
row (b0[1]!) [412400787463,558618574896,580818229600290,824784814092,598417928687634,567625193161752,704031073783818,551114836004,552205426705,604112905] 1796504189482743832770888434889583420007268284251461105449233927985566686015463349969560985234371392429391039775821404347358049951023003072437060312708212528308417745535435146418167317447566045256586966636772549639916688679612550062833095580004428042605073054022241446216515506696047202869354417301396313219478558023534337552881320561100826148305431512893948058398144523226980720288387666645734714124910983528420699927296345523461030444880775808841698715457987286506241004445926729711322438424800380986349378555336621941173055049267473886120531799353025549611698082418663731862547948229359214405979347508216156465812195949108478737555742342065189063814973781630699987617458421762,
row (b0[2]!) [584518273049,558631059463,541212682,844564584775692,618745958440,580818233790498,703966690182162,565432579866660,538214592,335708180] 48024963451897751619523197266495375138780358254288270886740644523776019257239626872225628674068849901017191722655536171112382172422759798449118349183617371127851018337092526664492846644122980856499189492070567969130837451059506128200005795707778013541062620253196115202272663509073500420639643666328433096739504335531988547179997878582415866673330482955203584254019665493889392235047092321941335889592471207681740022465272600975686859435723594819695740798108506457256650003469130469778359118509734351064199065319037275063067465478176085305057575274807301,
row (b0[3]!) [618878001159,552188645448,844571030357010,558618542160,567631604187153,703996747599882,343732684812,580819366219785,538067010,557313] 3613731949284784597641871641329130643943124660851622878687362791271565265656654352373493354033984987484957958585074235767878296348348422500247672588773796326182818534658283881637881367884689279775742714989221026588667632567677520554510612182108462348196884465990422096385303995367159740352746858567649979130680340581797157483834016165528752545523829699037204859942431069555824060615538247075585292044164731238319919002366658955529592286226319813803805900835899253750052249897838526889323697805350915446496668073314072462915590,
row (b0[4]!) [824784756743,618877980697,687467496458,567205331012,564358839083028,552238974000,554321453136,558631096386,277020706,570443788] 14969458043453742543160133355796259189304913552991404555665307239324457928242104495438124755197269380240350166428551868787797997744547666010541381022760976046241222871284284498236171144501580037184923876592804006104248255061810925105002375685735929289136645916339101149473514034468245471576482724566736986395255469230871810378166070467790098711366194446215932898674765378748380194709993446585910609792638454103635630528190463130215550838011897864781834,
row (b0[5]!) [584451231769,558748499975,567208509482,276088045580,844571030357010,618752246820,554336157768,551131613204,687465366576,526480] 249671561785450985061059495138574572043678166929969642895930209039207093349066137925918401901674929571560412462777514945920152265821366486956684798411224913368184954292605039277879555909743885377037870856100146705443814569145741512292110394271963914498272528737347233904593683763856589197292506059275370264831786611644551918775559353261882025667172228345314703496238227209485645737733158820683421304562321641871803191386738210462263754919400393670670,
row (b0[6]!) [554453534745,824801574919,584385175572,551131678792,565432579854384,572025420678162,703979567747082,567271362600,618745970700,0] 4794038228631402239653406628568278915571335771174997914876305955412071532606638451898547342690641241712288189447117896255328375054767189183875446282416671989571410202111167724148724700913900354448672562096107176404601233856815378368641483734419052780311944643880431024134170036214409021832464387017598465676413881876534901529409076763678525342549374337078796766591263244334257933017575752009807503827891027568507687645777935,
row (b0[7]!) [805535769,564461853253650,687496839175,598478058180618,554336127048,552176066608,270680076,580825745785890,558615300132,589857] 94479696045315468110149220610991402445453082916825030277051673384467550229613735393067835414522324501630430902800444056731932979108812445642464670167119809284894026803741502713668557169772416738297838455824744410546320532107752712398906918541659313168003763228930987016073061004509812252324386899376020782177164350933365577183102820367596029699681270771347239819194661465972955632716094151754172631056,
row (b0[8]!) [541524024,633628070531082,687266105361,824668342284,567004925961,551100223568,552188674120,584392523783,558618511425,269623392] 31060371865024486718119569263241436768377175922013091790840575951567231365655520653024245088260189434448254780739777897941360721788700952904889552269144350108598348897102502237333062160612584462918508237681096810161428837804830316626260098892024469450034207407196444185685288305898128659508503089426070762181042337639322473559409260019401891569301204453086155980995297310738,
row (b0[9]!) [552307068976,558647820295,554321510425,824735453194,538083400,687480047628,618748067874,553787428,584392511506,335677480] 3640189645846938552463429455121847878483689960292029655128997133812668845538007572753976248307614575479211024684113940339372572185046669000364466674596512789516088585308522149941337058146642871319516217264052867288302994134088912922220849678218209360142847977929288316813770400715606701805703181108738112732960035990241714023719701569210144434751502535283192952543251680731637907353239575,
row (b0[10]!) [567212642401,554336190506,618748053529,584518279175,558616413264,539107364,703963462680588,295056,551165263892,805376018] 33404684235990682790423803160203368758875248208155817580138043735623094703374932702787566539454701321789633551122983713126586328644046670568764873745526370989872668379107357162807284468802223570885559716596876111152923489633126147264780643663630757073681415902865845702322716145319903782049007977140730882418949079561063268227595862284114896433166765308707368985,
row (b0[11]!) [554336135265,618777415705,558748483591,687530330124,552176123952,553717794,277160697876,824784789540,570688578,538189984] 642440191610912144681509898905515342231119258901996303430443255073040359842852999081055882556129194338882309039867125647097270920401503953570938142777036677321713651099037286006029145290806169580770370078648676489079856443858345078660376239037755719145352176129841230778288413793040675623139415482508644707480030417674558313335261260316791118673946,
row (b0[12]!) [558750598164,618760544263,552071139353,687467470866,551131742218,824776394800,567212642338,570572812,541328464,335676452] 14061652078365095615199746032330020375195462187825631173936173553920891420130880719614534975062722333066266430857357539562466978707062762629636589634388435668288865926180541863518473371064724245708836477617903152439367518008013360475977862682333664948027205653570003476291118297678480391861999980540012554316432502649059934585487387,
row (b0[13]!) [962148220935,584251949068,618745987097,343740024852,567074194442,572022199455762,276971586,565441169788968,525572,528672] 2668276541492089314364193384538457408584956286298773626946408335886516514927107431149344357992169376492795135681369925493517304025580817077097120080153917119414718434991037651887266506705498832600801034959287761297074343772741349352059937851976899187299648272311113007061876215546585621010800382666866719,
row (b0[14]!) [824770105369,604373034,687471689735,552172978228,558681427986,564326658293772,567640200382497,540744,584388329537,295041] 245135798541485470190079866742645519912517222589418509682086833934909269182180325342806038230530340659599572357143538403165886345418389995395949967895791853635249625196834328092116676260944683243967442313463543845988675187006162850084673926282658732102324160987762529174869562993384194587026537757492487877275950333177298261455818482290048372513116939837311001,
row (b0[15]!) [824769073194,618752278535,584386281497,33,551232282660,703963494107148,567237808193,552238981168,541343874,558618525762] 87636801928102818682080453505657148061324584078668608145559193891739873715529618615729450946018313953539157431277263574596867122430085488786170384436394649542328923975058088320762476938810874827775012804030741812261815501875559480806518672885394495844280325009570027274116474139726421929126007476585180319444248886401235644319376918347513884,
row (b0[16]!) [805507114,567212605447,541360153,565428292224048,618877977620,292194164772,564393230223372,671352912,584385183810,532609] 1916653845100115289630454123052355527771529941510794507779729721014628301544554494870512903515489077246779939212646344961499779981712965091616707086999120078421187217014465258316173347900451099048490995692671049618636151463590280354992196931133643425205986620597784067418030425946969238844959677502267032265452864585148155938,
row (b0[17]!) [570884103,824769036300,687467495449,618744817684,567237812292,528402,565441172938785,564333083953188,545392705,270696528] 1698891282856760947564272888186554332145285899224820997801052040978137396602896325010736072759505601528374286564005023692452630850801930599320174139893094478354334835337863842515368632854688094883583300309440808599170793794642586041745267678273495570540674428735725358116444049132828119337088843821,
row (b0[18]!) [406947865,567237746695,539100240,618744907824,584400961546,704031073781772,572023222895652,805347348,538058820,541335712] 30827583599668099308052091698745673391416739878540505183907335732913625280689638391562400676127354201822504429655078586213280691820058561382482196143101083186834692753544019410027342514002040256239876875322915808249601882395734086739802074890791408302189489914948518798723195843493831217769891501117759523,
row (b0[19]!) [618760675335,824772233241,584386217028,552180155412,564358904039436,553975938,687467446282,554320412744,558748468260,80] 74495575007117952049383345434489380284851414057448874838118714956744353029194588347832818280790867809415595263122809671216742575460415731519760222240115633857218225931592487368125872264455760718942949130982313215314511258055453939908028356389165891179302571818203880602697629609606503035023838348512200135442500690246209308479840292,
row (b0[20]!) [541466722,824801562649,558547124231,552238989324,564326628933672,580821448728609,703979567747082,20,618777412626,557313] 6279322968661091358996331066680048512304782567632454142960492963386495219438780636218012750720641870837150478556334512778411996799702131910179555087653672125189002716281031538858333990880979751014951071284092741523139163842434304286174023673470926357765463344776831823690717014172952980984099677383901222,
row (b0[21]!) [939624468,598410478503948,558681440263,285347880,618748084249,564326633127972,567631604155440,580851512446986,73761,514] 3992441642550356063124102731340748188846086829546053424518310627535807629878264678944182118236864078919150484630142731928836703918076603382937372628524900315171964428411221204318028884124941633226979655094250103484048207604171578136461245618918824928492260075530503277361795120,
row (b0[22]!) [567212736519,859131938841,567691732623378,564461857441812,703966698570762,270680132,272,633594785611788,552045970468,520] 3499071547464699844185328994734889575608924677072311802854001766728579484241661700007872962491063405886914564936057441235710357735314898929934213562649376199554751807457642242973104915636155783040073893461101492334103310363084627024796230112230931189483477990665120414209361963,
row (b0[23]!) [554454564906,552176074849,805439513,558681341959,537987108,687465373716,584400904260,540832,618752249874,302186508] 24308090467392001889026248834296714011265411607242577651672375386735424735443138156044921253806911822224438990553371435991760957022030871683455580430116881695685208286059716738809658956826376340597148308251699850139726151999538276974178658712009536530962767762982967072806179193220866315282051127
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq0 : b0 = d0.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified0 : d0.all (quick 10 blocks) = true := by
  decide +kernel

private def d44 : Array Row := #[
row (b44[0]!) [608469138,833391509511,587596812,687530354708,552176066657,525378,277226754073,285347912,0,0] 270245673274599427051988849526816674249917062437,
row (b44[1]!) [608438297,813844577,704970759,554042410,539164684,551131613204,272769104,138485808,278564,0] 477285544594075616838744042824102240091561489630389501,
row (b44[2]!) [608438297,822218794,721831411719,558618527841,539362376,538247180,139312,192,302057492,36] 11228429008804139231874425654423980653767189755,
row (b44[3]!) [612663303,822218794,153191436,721825107993,277020708,539295764,554454550576,266376,80,513] 4416658437942988845432594018772370177986631076064508,
row (b44[4]!) [872564772,403744788,679743585,601572442119,135240,277193232409,285280268,541360208,514,513] 233867953654955678668918334937079721268227544264,
row (b44[5]!) [621027335,679743585,403744788,838930457,551165249572,277226766348,552188645448,528544,66,0] 7517123571688984329237038411925516270798844039784419117286650,
row (b44[6]!) [813830241,621151268,721839792135,541329544,552205357081,538185794,149516,335587348,192,48] 311206083903964349761388542527606630027224755846507886878744956149,
row (b44[7]!) [403787818,704970759,562911395937,538198208,569385291848,824702963737,604250242,272769072,0,0] 527568818671441634414356727913110414333371713,
row (b44[8]!) [805458017,403783722,704970759,556040264,604119076,562911445040,266265,551114901572,270402,0] 24191414634604390187998265524070862710251913441303827304736066,
row (b44[9]!) [839057415,556139592,276975713,671416345,564326633115696,562926092354,272711722,604112932,0,0] 527957081848776007622322385885861762533221705,
row (b44[10]!) [872579079,270684257,403783722,294980,584388315208,549521456,569360187428,525584,655385,136] 4885417525924458461235598798153055,
row (b44[11]!) [556015812,618879035412,549732449,721827203097,824776409095,335691812,270606384,288,130,513] 4431407648360942833638965331669904528055069036668125,
row (b44[12]!) [839061529,556139592,270680161,618760667143,551102267434,66,562976393264,671358996,136,36] 28390816612962946663809362601400831395064,
row (b44[13]!) [872579079,584386285593,569486942244,687471690772,538198058,549748880,142673968,272762960,0,0] 62972670541555170560027476542622168325,
row (b44[14]!) [872550425,394288,562911395937,721839792135,551102382122,302057492,556015684,133200,36,136] 115699758717418188982149427555154407665725494369094258652712951880962,
row (b44[15]!) [403787818,569360126049,588746197017,627350601735,538183872,655620,786480,302137410,136,12] 221666805227794655793607439749860054832498,
row (b44[16]!) [403787818,679743554,588746197017,569360126049,824801566727,551114965004,590082,295056,48,0] 528601663922836094720119342782390053133573390,
row (b44[17]!) [403787818,542817,675610649,833425031175,564326641508388,590112,285376578,570691714,136,12] 485316529873045702085922864213232111011,
row (b44[18]!) [403787818,859144527879,675553346,569355935841,551165263884,618745860121,545538240,130,48,0] 26932713500845178780251059077944226177442022808,
row (b44[19]!) [403787818,556015713,675577881,893495853063,551102349384,532624,584400898060,270729252,66,0] 17924807296176943264056198411669732511141,
row (b44[20]!) [872562724,704913492,541459498,569355935841,545456135,309376124953,538183728,285345864,12,0] 527575366947556809778427360433319780360129996,
row (b44[21]!) [556139532,805458017,612646919,588681248793,525600,671416362,136,276987970,272762960,69680] 32387893405091704824076163345739489111436,
row (b44[22]!) [805458017,556139532,588681248793,679804935,551106543684,604258346,302123088,266306,73776,0] 38653928886841833259320848615323146691953369908959588760224972,
row (b44[23]!) [813846625,556139588,618777419783,588746197017,551102382122,655408,277193244684,66,278600,0] 4437209394246182319567919325682361718404132859415783
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq44 : b44 = d44.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified44 : d44.all (quick 10 blocks) = true := by
  decide +kernel

end E19TenData
