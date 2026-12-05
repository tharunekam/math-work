import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1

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

private def d1 : Array Row := #[
row (b1[0]!) [547750932,618760544263,824835084313,687530360844,567237808194,564328805769234,276957252,554321453153,557136,147490] 10637684378251115279702986147753650677613242885493003266694096449369675328473937053087837548955229819631678286543074132735518041987437356561592934442505355277386353532104841825563851769086211092245775179508394489771623820082960917171081292847786707588591736278338604025460083606861881,
row (b1[1]!) [558618542162,618777415705,567338435596,554320412714,824709267463,570753154,551114965028,526472,671358996,270664772] 5280290202357876972039270678425267960213882255680734923679052889919331666342484628477830994373166554381483195149127733140736221546770592807833154412342633617159062629091991963924813742920189577542086514562942767426316273793568856134621137183685465342657629756872345196332327836890181698,
row (b1[2]!) [554327754849,551114838058,618745958425,805355527,539231424,687496824852,584388314184,567271391244,558748483620,136] 164104211778519401817156579964584582094322053121626364453612308587169400051256970671417935462375011434567949085290007218396410599719000821166207678997196577699029410321291709651238156270840196141209647352499343349311914847166019432122436232482233911639515820811637354982543869374533,
row (b1[3]!) [554043489,687467479082,618752262151,552071139353,554386464786,584400897090,824772206640,538116116,545522724,294924] 1301243651293616230825666792848187857447927694835558055819190532832474532218695337321550318528917483240143616562423641524033031862201052129071434375916985818070932022687748578515961717630041147574134482797379124029029248568568585868859811618770589975350743656636117062,
row (b1[4]!) [687464337450,618877980697,584392523783,824772232210,525472,567625160663088,539263168,567271360524,545538114,266376] 97572244323948604043114517342030651537691033913850338499224358633994196037984810889172718610197012517540344515675425260027388729172496887102795696779229871556406874393043713173136405191719458574922955736305205544450118133207639236471464625256607654726036464987804677460041,
row (b1[5]!) [558616432737,618877992967,554386458649,570557520,687464321066,551102382098,824776394788,552188674060,553943112,264] 1456458436694532723845895499142778101745737002324266571019658256418668599311283724339788508619273844032461972166068055991387022255028790502106701683069381094636453677250340016746086889266639035248664668284553005427180471723467253334303271558021092906968875075,
row (b1[6]!) [604377130,567237746695,554386489369,824770135060,539238468,572023207182372,598410478503948,671367234,144,538058800] 262963123871970025482532465371775801411260497095855319673632554151613486799834888321684697147053855476073456483755550325014526554606481477904575112768020609819891668852123178871436534872231907593291374448730253750961501398290381531550658630,
row (b1[7]!) [939623444,572038239553572,554386473002,552176066640,283669217287,584386154521,567237806152,618744909842,12,525472] 347667311867432327481829505540384343742828929320429526008599132980281280771231802684155399927990022631753906469630574772394393188011889525787083755002523747683201661578098129704835910419769435762746746381942157383,
row (b1[8]!) [687498924057,824778523668,618877984775,525572,554327737424,567205363748,584400900168,552238891020,545407042,163858] 112634508519507154726824011702382315055743695791949016759658654737306567511355218201313872344524915340861095432150132344869901680543720967377609598687908248330013800349391241836302515055619633852946276256547739140267046643867878556033797525898873329124560598187169347967301711,
row (b1[9]!) [554336135265,826949046297,412400787463,703963462680588,551165247524,567071023138,545554564,584392572948,604246034,0] 8185888867263198979716516983602728334609776904206913215401784335173382339059467446900006563640189657737151556198158312369044100709881138035770832612575387081537150824742703872581077834020847469311754135855645940379709059822250345914958164927697602025535569,
row (b1[10]!) [805447777,584386154521,687480053767,558615384098,551102382120,633628070529036,552306032676,541392944,528,276987970] 1741872412414391705187242228494767814548036491511914607277221211263066656137478003606465213954323388256543483794689370415398088456424133497458070277007095318542063199788327555680083678378673783145215393022636657617263232393937204079924900295613855528753858627,
row (b1[11]!) [289548385,671416345,824709267463,538312738,554320347176,598417928687634,539263108,618745987084,553844772,545407042] 25396073659977510023395635069831218576545839864006032909824893278612669845874863713226600190045577279240624805505766242030811418751762629180232498572760884647720735793292157747882809148866203491652973778944979105623974382073124580581626958231624,
row (b1[12]!) [567208454241,618745991193,558647820295,138584039442,539295792,541343810,824784750604,551232282644,570695872,655617] 15627860295015735797189283515688791533863191958071788004660080865330944732357287797375380330486174491627283066017374378803139133133751879079113145765869754511770499524785352190742120347295106168049143526068001200730477084047968413392144019923484140484623472368302153,
row (b1[13]!) [687501019161,554336135265,567338409991,584392523844,824772214818,564326691807252,633594817038348,539100208,532800,0] 27536558614400092845509991141712232552375962923104989957635501438565489228830659788503777128774290744428837698103419302934689349561296100841929349841207644708725297007266183972939831539723549901892222912464392662961599823595319048898307665705034,
row (b1[14]!) [824778523668,584522467353,687480053767,538189860,567205363746,572023207170096,554386473000,604274706,552071151628,0] 15322990481884591687294132492636906568488968308942195615790954251719197710960292258009744606653970821745755158166048705671233223723102267058421057421610025049496892796061874607451490784714622878558022980702724642548822308495066055480930839255554122,
row (b1[15]!) [809642081,687530360839,618745860121,552205434952,564461865830412,545394706,567205331010,292193112104,584392572948,0] 90364470560990958647544971442088810760010496770026444434657241359918902902165991603680080504835112679807281856786385983658536819496682476421164894127816872188106195236158487912483524976859269418741612519968711759568836797839438,
row (b1[16]!) [604405767,567208454241,687465369625,551114965028,558681440290,276959312,844563512082444,541138962,539009044,557313] 241645150206677597308367053216505388081686201323814924777552404569717814630078837654058252225761643843132840154516599855034296693570229496802980576194926057613870665047192199895063082091301847842115172747201259323422356889603181195472752001552088520784,
row (b1[17]!) [839057433,567208454241,618877992967,327692,567631603122210,564326641504296,687480047652,565425096171540,545394706,0] 90365196067783641919523118587628015376246776168556871373762521343301217385852843066107916292486915595991871420997509610838194292098505099067095709423609351875320931855354961382195390205680253949625872048400835842231578973919313,
row (b1[18]!) [962144012313,567208454241,618745970700,554252148754,551165235248,283635695623,572055419422740,539246628,570688584,0] 40763052990670279862665973442831874313838626499086086757195790748685893936047733528180889037225363934240044331856453680295842466092527633513157914591108005291152998788584506952636138536223142517876435983141123089450453592135763,
row (b1[19]!) [691791792153,567340532748,824717647879,538116130,598410428223498,633602300743698,552188674120,532528,335683604,260] 446449045472148067936930397917357196557866998797042108478306413240868870029716700579307250217549084385819545734210136936803386047612011901157976420165025127447724625343253748972220330066020042963592386722341214890519879865073751,
row (b1[20]!) [696086773767,618880077849,805503016,552180191280,567208412170,541343816,564393213462540,584385171474,167839764,129] 217767952851790125456865210580570816890481249919800502184225718233571164470053401120522812260316990667610164076441902417695412129891628168807120068921356814683718591564892613018677246772157528600112161746530826408005834665891744186456,
row (b1[21]!) [539426868,618752247841,687496824844,824801562649,551100223584,584400897096,545406983,554320347178,567208452161,18] 1589033210602925516681110976435220578505361819928239533565664525232240464887995921154626009102532939618496182948520984470775432879213341154705697986407897285990169511771259051176169816185821182611538643322948,
row (b1[22]!) [805535769,687464337450,558681440263,618752249889,554352904264,564461851164684,552188649537,553912449,557316,36882] 29569313469770261473173259576837328272782742721840806548196812545817950943055426406436909599517327748296741381117788271889741767057092242358587278756366993978511534630911518718138797496690499265197128424945444910201468403302501374276541688371275,
row (b1[23]!) [604405767,687464337450,584451229721,552188649568,567631669134354,805372976,564326641508388,553715724,545525889,132] 270750062973113292730393886184294797407812803190261483538384403700800812626077613083432043444849260233119816989100473175491375094913857086271537539810162711992224493796250248483265606997623642513964625466846473730682964
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq1 : b1 = d1.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified1 : d1.all (quick 10 blocks) = true := by
  decide +kernel

private def d2 : Array Row := #[
row (b2[0]!) [939610154,572025387156498,552205484057,584451235847,538198112,618744909872,580819300196388,541132833,133132,270480] 1088349500964354070573020072192516715935617974218262876336040346805047674707243692180183391645631133026045917799432463917048356850855671688871746989899659860867149311468159444880857330121441372,
row (b2[1]!) [538120234,552305987609,584468013063,844564592100372,257,567237805122,687467463728,541335712,558616428640,603998220] 51329901545273984976713138960381846111511420685428954729249450739999716352148663842889622760247081344954708459570932581361411570682356153190304488957466804972582828126618101135290659848804075175041440609373134920251761399907,
row (b2[2]!) [538120234,687496839175,132114,633594785611788,270496,584518273049,841956262948,554386472993,558616379412,539234376] 20641611931588655263324392126225911173534466795391989008328774835196415189665810346470015696502381181583368068669527621934604516986566876625925581072961598750745966216990718838369488790772628063426669,
row (b2[3]!) [872579097,551114969130,554453508129,687471640583,277176452108,584388321298,572055419422740,540802,552172863524,96] 309395442322219183460589162420927818071262026857062578029745206983489885954513690542434100567159113600845510750388251003279716530997267012286199129226724993693563097080386415295792524603604806420595,
row (b2[4]!) [406947865,618760675335,520,567624087969840,552180188180,687278687242,598478058178572,538214468,786576,567206412324] 9352807151392555980647429474764024124018974688608437089692468856835555657564900664129548844696606919686395752975869342968633110679727087507355129084929801566239867032168073575209640398822573599808239404867199536758646757855425130885220,
row (b2[5]!) [406947865,592990896135,580851512446986,604242956,786497,538052656,703964542698516,539295888,554327769168,142643218] 2493265525714478961080561952411087593725377106809614238885498531293797749604917946963968381295040238485255183094509295049251598537007111099909673420395354683160801869561863367797676604247922390531316616491118,
row (b2[6]!) [567208445026,721839792135,618745857036,552314421284,824770105369,567657388639242,558615429140,538247216,138453010,0] 1953995229594890417624958317255887917246594528175145053385223676743259366738837811317654534403471570953339849179596069752869392863728297770569700839069879075724222098654387487410292200192675193941945584842863,
row (b2[7]!) [558749534244,618748084249,824784789511,554321453153,551165143060,553918656,671383564,570703940,539103280,130] 1506807306008357260674814215654791304318461678093467279878536206029035461079197463072676309978595548394656528326260039332010544223480857437419013089074610909884777567096433118713150562531198519400239173487902838455546002,
row (b2[8]!) [554327754849,618879035412,552238878745,687480053767,537989168,584388321360,553912452,824801560588,532672,288] 60366129534501299182424293000500571684960764866203083927807405288386686428609338963640365998876794068924541781304711969620787612032514454217684196114522991421572163322506089306731473458246579571685973408533328502332462231702,
row (b2[9]!) [556011617,618879035412,687530348569,558647934983,550997395468,805453892,584392511568,554336127048,270671920,0] 32475178841032216521193191837472021753113538107087101347281063733884399959379468372443540527364562951548078921490732158929404379252165397355630831476344614907137655262581496020502063568021004149454177869448114327,
row (b2[10]!) [689677832217,618879035412,824776409095,558631096386,554321461345,584316897292,567208476744,551106449456,288,0] 978812938197109091064238101697453848054338050285712841470572598513924214975521739480354318435653599345886743806640139935467131662131949755826575938124342160831536075273649727503134124946398204696618034985771713460990104,
row (b2[11]!) [403787818,824772200473,558618525793,618752163847,538183692,540832,687496830994,541343936,552238981156,557186] 3707270976341283776286139867628749672796766078597871447637327459960369244332810315687356558911710248292521469915658161824713105175066169998834786668990751958448858460795784988312187088148652976957151741479067,
row (b2[12]!) [552180273249,604374058,687480053767,824702963737,550997346316,570753154,558616350768,554352910416,553914560,0] 115126611861750049810827436728919310497562067334100647742842942297232085504790976181324695661212449876234106653091889342991794140293628171649345807756356204295914728015011528807616973704535341972636893331,
row (b2[13]!) [558236714,618777415705,558631157767,824735451148,550965944356,570572868,671359042,539295880,272793680,264240] 55110850708446396888921048961283391876053444553007169384227512520288556503105720358528353638195880506287836991801642909922566389207382030476408470171660825631049185660468644418867446723707028,
row (b2[14]!) [675561514,567339452428,824776409095,558618477586,552239005721,270606372,302137412,618752247856,570621972,513] 197695822175049914524612742768515726023642484615558232100913192416259678219103854181732447443297015299685810501926258215543886514011197890363157818632050393629480681049620176568705806913056920,
row (b2[15]!) [560766009441,571634425890,687496839175,584451231769,551100284976,618752278546,292194160680,824776394788,12,0] 10445373846338603606047406101941986189019759672493093363807241456645748347391838017338222809314532352213767213846973303795529000892206277631843649339835316925824031881276864769798416301614788776,
row (b2[16]!) [547750992,805405716,588681248793,618752163847,538066978,687480047628,567271362600,302123076,279340720146,136] 31559022299162990067509990247213333725273278870702376265471013127338651819074809511865792263061073354228846309845888417102152179794283778346072644931149898600333677755223886398908290761388455207506091,
row (b2[17]!) [560778580065,721827203097,554454564898,824835096588,618777413652,567271366663,564326641508388,276893714,40,0] 1852443672677908448721543565371380709035021874060973772800606715570766485496672248475595876538238868807135672727470907073156807582358974059289014553324685072762801729871626767810597828357899354662670248097969,
row (b2[18]!) [687464294420,567208446049,618760667143,584386232396,552205422617,824776411172,541197360,538190016,532864,320] 8496498389962084129593008572098413191347398641076411921132899667912858911275100035623296814893934051327470514396641002275860687099706711290399782402352294188295688134817565573189287159861941467025167381969921646788802,
row (b2[19]!) [551131689042,824784789511,554321510425,618748052522,558748501012,570688642,671367236,539295904,270384,540708] 126758620701617269524167306599607052263137049093404695381394460300562204669816691846594798906703123354107691364055659991857680363300585012022233719273575767133099415240513061906549756916744082766373597379,
row (b2[20]!) [554045537,824801566727,554386473002,552180318228,633595858305036,558615316516,687496826905,538198146,557192,0] 957738021601307060925698738982144666821581215548046041745573189338110487630683280018543593957275292909513755547690087696206800197562709557171205076604536716609466564,
row (b2[21]!) [824843485191,551102332970,584386154521,687496841228,552188645473,553918500,263328,545652756,541393026,589953] 14570342729706301784792062766528120579188835322720634598154234614634437066925679918755477949763771774385818899795576369099608782083932331870508837483879284307993166112531108088476276763418742670024496235009994726551546051,
row (b2[22]!) [541466721,584388378649,618760638506,558615316516,553943052,824784789511,671352900,552239005716,525442,132144] 55334651041107890855805739124296624416115558453934064505252484100040519061335198032060850969540646016183891571544000670921823392583179396708268016414809509241440526710586536093085259987773636,
row (b2[23]!) [962148220935,618748067882,554386489369,552188645473,276094339108,570695700,558616413252,553781260,538214592,0] 805411509061234344223556847694486078505396377297941751161834536308387594979842862711824312032298321176207663710238312828299449444004278469
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq2 : b2 = d2.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified2 : d2.all (quick 10 blocks) = true := by
  decide +kernel

private def d3 : Array Row := #[
row (b3[0]!) [281167969,618760667143,824835090452,552306020377,580819300196388,584385175618,525632,541360208,655408,532612] 25580911178703708020345275139834784281876579192571092287504449926805211986054704906587243634049227630052259837418870705259757209350700411878061902217441131380941632629873776341160331276480440380190931,
row (b3[1]!) [805392426,558618527841,552205484057,584400904199,567271391244,604250160,541458504,687464319012,264321,525444] 1166111823478962781286158784126542200318785314829322914577076525756439455542250884516981084226254154277785288416498828333278369289187454161853979993296911788491308033134519550806338220060925017156266369103290569,
row (b3[2]!) [824786912268,551119159338,687496830983,584518275097,580818233788452,604244097,558681428016,541229136,526600,0] 17519774051486879421098484135901099968779202228830299657367758846027958469204445952478155524038179950860796631696544470810332254935369937452561718424696363845971180191805501599137468424116481577158,
row (b3[3]!) [584386285593,824786912268,553975815,618877986836,551131684930,526593,687480053796,558618510384,516,276987984] 1363476255835909730906315535227272666840109745205936787807132700755684853924795992192136798716309696258420589877387959237693746614241375090508184891926349818468452187743572910583153017643643869147337,
row (b3[4]!) [538251306,805455969,567237812231,687465336857,558615367728,135333900,618752278548,570818632,541343936,526416] 31658295133036164841857793049473935080892189831938991755518733313038075578434963524802688950636834241972680455141479905525635861585212865587219412061196703132231283096351228106,
row (b3[5]!) [809650248,618760642567,551232278570,567212642401,558681456660,552104661017,703963462680588,129,570689616,288] 483309685212017678847681393251249294991415572999031013677619482585551313579588111914426896531992199815170271745152367256169895836893537052732062239503184084,
row (b3[6]!) [813830241,584518275097,554336190506,550982721572,567271366663,618744823820,552176059472,270696468,671383618,0] 2395308400822231633151746156804151015531177822697223302331404597765692534393222256292386730405372692415207807736129737906521115446951638770959802712755904327390795177684457514187501780,
row (b3[7]!) [618794196999,558618527841,671416362,552306020377,270696520,805502988,551106447380,541197392,570688644,540708] 233874386897049688927042420173970516388867246861055824428460804569651319755937676190982693841973530248480155582633788916842251858166513212675834529372647066519787909310932137533888054724254606248967458689198151679582105798,
row (b3[8]!) [584468013063,554327754849,618877980697,567205302314,671383572,48,552176091208,551100284940,805438532,532546] 162887889351108067427803620079851425934747240108678594085070016340786833493369857871571956998456818329579489584939900121074922962436909198550387752028371284885621826674150253040553292334084415828909672598,
row (b3[9]!) [822218849,276104814628,552205357081,618877986836,687471673351,554386464816,545525952,584386216972,66,525472] 2401532674689596745938672304763567901044054524571943351984954976182954115603943347153517159951362233097259003447678930433866303445568199160671528316464846003857222475870299752532164759,
row (b3[10]!) [558815559687,554327754849,618745958425,805376042,539263056,584250892308,564341665499172,655617,553914528,12] 19397947938645034277138417597406957099147556847098406882757023632031594072796643373188255913101797308146629624079015828732967156795070102626840689377239762743432166809635460204929773776,
row (b3[11]!) [872564748,567212642401,167841817,554336190506,687270313991,551102324816,572055419422740,384,539231268,557314] 913831132160227652724827643179003813320728828420806744832866917446623047872664726164054784518830674510999390109120520979333441153541479955087206035002570961,
row (b3[12]!) [567340532748,824769073194,618752163847,552176123929,343740026898,545394754,584385183816,538198176,655648,516] 1299721414665281545445869762968675809196750628889886915044028545004735495254957521288407709783152953596000861433911757514257130437954352426933455780103961365978373105942802819295,
row (b3[13]!) [541460577,551165251626,824709267463,618748084249,584392508484,294924,558631157796,553787458,526416,671351826] 292540882232370308097563509315608497616289690767039117144727317858233157214553037104069264577424690000015154952194879066600702789740994986633779943264363646086713683423545920879395019,
row (b3[14]!) [558237793,618760638506,558681456647,526480,687496824857,844563518361618,525576,584388321360,269553712,196620] 11298250090852543017988876974419658107774089410447143789891718620802162541848001162111612833338523223525991433174638452781183123549072301127132077921131845588259020,
row (b3[15]!) [675610649,558750598164,824709267463,567208509482,584400904260,564333083953188,618777412626,276119502860,514,0] 40100088749732764903155643223211908626433749242493304277808285268158659522205726187047614793061990186738518119290512620455654474534871442711093191801540258008428757,
row (b3[16]!) [552188609548,584520372249,696120295431,541147178,151068708,618777412628,553914560,805441554,263328,538189890] 2541032445183132074356207310760338041270392822619747788735387083860301037141439477876078692648016218197061152988857938754522580623025114887931296922625055357156415771575629586951905693673685,
row (b3[17]!) [558647951367,567340532748,687530348569,551114903594,554327769154,552176066608,584250892308,805376018,257,576] 198592531926188371368915273552228524651242018248456914101071958098862227120212078684489313681719730272978000920644961641643096716647171167552519165856443771976610648605298164896518995540070605,
row (b3[18]!) [558750598164,687480049706,635932147719,552176123929,151062540,343740026898,550968041520,541360257,557313,768] 1163011463200025590354439497016595362037327996702632097423724844308448676883190304304930143535674919859274072476425335857796614475803776711378977726713287745931145422,
row (b3[19]!) [688132193,618880077849,824769030164,584400838663,564393230223372,558647873616,264,567624094255152,526404,192] 4334178481228188221484185317543521559363815339083411742413985326874833288804163084372430486062321167066878287483196271043717558885061040985125299967363826664336487641302,
row (b3[20]!) [939610154,558616428641,551114901540,567237740556,343740039175,618752249874,584388378649,541328544,129,526408] 342001966942027483293679147942752250998229493752834216767299457200477034265517698890436039519022825500349621561520520450275,
row (b3[21]!) [538071082,567338435596,552243200025,824776376327,604244097,263298,671367240,570695746,554352967698,545341476] 308143860721973807830356275122281216215717114436924210820275104793790251041987620697703302731889745523414606377076245208495399436919765443843556647131067458759624069768083731260717254,
row (b3[22]!) [829071393810,618744926250,687480053767,584518275097,132108,551106576420,558616445008,335677488,540738,526624] 4122912155137708344251389614194557183432252005457645471865487903144320908297545820151171510348121922407993290714445693959887722680140178892160084320318356116488360,
row (b3[23]!) [558815559687,805457962,671359073,584251936793,604244104,553811980,552176059472,554352844818,551114836004,257] 601562772493991495644653887802531196716649052580970429180312913736169499186014331809641088759005791499057121096771027065816038451119805294991542915817366266085306571
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq3 : b3 = d3.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified3 : d3.all (quick 10 blocks) = true := by
  decide +kernel

private def d4 : Array Row := #[
row (b4[0]!) [872547370,552180273249,554321510425,292225615884,687496839175,564328774311984,540740,558748438546,570688648,0] 69151893114995312435415270462986748204359769064840315122328258129623039173634703543428829965190055648689204865243411927275477639485386956,
row (b4[1]!) [962148220935,618744926250,567271360548,528648,558616445008,584388378649,552188609548,564358845370386,132162,0] 21910570410106278495955744074193608483266531703872332528334046003232689675639384156219243973396179514047504861687509754285657907232047311,
row (b4[2]!) [688136199,604377113,824835065868,554386457642,545523809,552188674116,557313,550965952548,302063636,142673968] 890283779440034791306891428811241347036366426604639046442010998164550272987378158365225748944016525420831553850814199361746488532272055066837,
row (b4[3]!) [551133794376,554336135265,687530348569,584392458247,824769005580,545522756,604373032,260,553812034,539164720] 110795177864011724305331056224456116251446956694325208499368265482077656631978033593275860369805938733183064205832893943462889191556462439792012179568741811491184197950812754311444203718,
row (b4[4]!) [289548385,687498924057,558681456647,584518287372,824784789540,567074162728,538190016,526384,604111890,528641] 1107724805397640391909943097831287067990868092720538123509371575456565160518175201520130599478663909320187045543486336417184714512643705991849504149753807784184580467811331320784629240420720855,
row (b4[5]!) [557983841,584518275097,687471673351,805355532,558681440292,551133777992,633598005780498,278720,539231392,66] 4835389931468608872331939357614845070799074894134155444858444971390853553124728865191767663372081690272499401717971616929876228362143816155452830988884081818374702487768,
row (b4[6]!) [567208454241,618779512857,593041178631,655617,135333924,551232290828,552188674116,554327801904,786450,73748] 116680098884012802251137713106052830994489182950632557847660079694079301514265244212171065096725345522418700397584607441028054402899571967197686993794210078830933307943440541421852749806581724964502544853152051137265150117,
row (b4[7]!) [554355064857,824778523668,584459632647,558631093284,538054704,553811980,618877984786,539231312,655428,266306] 5335186850496012954173983618313961331669992994907934881895682398983626353861204656575477905950930283444460542850332239612905275284724782374104931690543995330712858773594792486684998626515241324071578776974514512029,
row (b4[8]!) [612665364,567208454241,584451231769,565425096179724,292193112104,805453831,551232276528,554327801874,655396,0] 24097352755153580725409317673600679765180358844752778341445736446288685719450146809269935533972305197709007786240854974847293264657145538326414041927091588912328954371120999409772276352353093327011,
row (b4[9]!) [618779512857,824778523668,584392589319,545587236,687464300556,564328805769234,552188579880,541458498,540801,0] 2897821247555033965883146741207075943817366822155784283160978538861257053643561662519519838978026676549644952384790803988984794130737824654496797528807080448830186261048943716123897147865331,
row (b4[10]!) [636057853959,824778523668,584451231769,551133790220,687464321072,565441169793060,541335744,558618542146,18,0] 4924029335912983880024014100756873873176333342248416118694426895903629600015941779190678366849294356938323369554152818221525882363260644998247896050885442448738031081721,
row (b4[11]!) [688136289,554355064857,618760644644,558681456647,539231244,266312,564461851156500,69680,805441616,570557458] 4946592228624177900362356739692608687252816446088154158957371753603720723818099183670946399797952609928267231282673768625481156937866361746812289119334765072585434671353,
row (b4[12]!) [822218849,687498924057,584266620935,552180285460,135348260,67632,564328839290898,541393034,604373004,532737] 41612982524065976660529655037631357414854613157368338404155854969324318369773802179782194546402020724197552069180516674589278519531839137093254133347959774023850638895439329537,
row (b4[13]!) [807555169,618744916016,687530352647,554352838681,393250,584388255762,545341476,567212671044,551114965004,129] 8005009218890112652869139752196360009446972636302060201295465801149534358989931172412306140375792796713916159897365420464143407776727156286307980308722104735703009484,
row (b4[14]!) [289548385,826982567961,687471640583,550997395468,132168,618744922152,584518275090,553783330,528704,545554512] 1061692289308051052581046079458890404054519812248177328216433774334034627266497764058598578891533892973675958496996966418959528622302561611447698145220489755537531399135450,
row (b4[15]!) [671387673,807538785,584266620935,567205308484,554453516328,572089779128340,550898810892,277020690,272,589984] 6647201695978535138668053691996983260298318811257921942552903652473835906750140299692012099321941151185881368851309765748330091394036831428908270254015498204071640240509098,
row (b4[16]!) [807583812,144802836,567271268359,687467464729,633610890676236,294930,532560,551232282660,541335744,570688644] 60237456956632768239142263849391414659500016561092946001483182530739337819573996617087741004440115937092953548818838616721051854060767013569937113993064225786904617305987298,
row (b4[17]!) [541206625,826949046297,558664712199,540738,551165235218,633594800277516,671170600,584518279188,276956196,260] 42417168902776733930529507253227567274552856568084622347637054055189668050873390676268571745851103410420116775947076914607139916927829963027499397775609123985274799351419853036,
row (b4[18]!) [567371964423,805447777,671416338,618744926242,276893744,541329488,552176123929,551114836008,545391652,557068] 2998546231932545567536389310297029572335982141104675019243369676580577243149641549770026964810570660442921391813373007610143824302255743086044888218126929961676604838299066750381694067706055,
row (b4[19]!) [839002192,558616432737,618760544263,551165118476,272761928,567212703780,69666,554453501977,671351856,526496] 88796417060784873204412705697581520525848601940783331104730361434002399265462488065571528221155033997955204707889526647018909981206677704,
row (b4[20]!) [558616432737,554352838681,962156601351,551114909764,567205240866,584451228684,552176123952,618752151570,160,0] 2433552173843800241005983578806240142726657399748306723086020083610543832799214222759330892182829466335063454647617358774776662187785570579921566780182880543834409166,
row (b4[21]!) [604405767,289548385,671352857,567624152948754,564393213462540,570560592,552180253764,786504,540708,545327152] 53988425360548333526891096504288785848549818891417183557857572702400301023900139960075609016028972015566494030237080683973077907669760863954620702695570760274832576564406378227929,
row (b4[22]!) [289548385,786457,704970759,276090128424,538312772,633595858305036,558647934994,552180203556,528,554201849890] 8641061965196578096295165038572705594544888722316896464418811606210914167655000876962386404029899288883420449828761412579038928951273678850701060314,
row (b4[23]!) [539250785,962144012313,584266620935,564333071370288,618744916004,567691732623378,567237869580,545423440,258,0] 16886612126481303238021233827535105019077936274876509457847409007756363495194998589677454282349874109163806113041671586924391426475807151576888126662876
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq4 : b4 = d4.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified4 : d4.all (quick 10 blocks) = true := by
  decide +kernel

private def d5 : Array Row := #[
row (b5[0]!) [618745991193,584392589319,824778523668,554320338978,558647808018,565492709376012,551232276520,540932,655632,0] 1754623591507524175129029194513008438947982331331105404276377365023063763364655081680460560691253642407580682596365470851295470966246989920134102162096304810931504035464991530731878771469117082227817818417373,
row (b5[1]!) [570769415,824805754905,567208454241,537968652,671383570,567624102649890,618877984788,539238592,545523841,68] 609830080662287649232975131184438413181800497052344053001606509836125727714546432684093694347285186206569260033533018475318569407837670588051863664644735470725343,
row (b5[2]!) [545669127,554352912464,824805754905,539238497,567208386594,598478058178572,604242984,687465369648,525504,20] 3033626867278228275234040048651538091296806104597241831511545952608602040390697275556196812520166263461959827029016722761153642381740831110430338154198046421667295117684001482897420714830046,
row (b5[3]!) [822224964,552239009817,558618477586,554327801904,687496830983,618744815636,584518273036,525570,135348258,144] 8732176572967442295302542836962627135539401195613192252803874762478005787639237505602971060522596359010004418705688636400442788861857192557209824,
row (b5[4]!) [962144012313,552180289616,144802836,551165247500,558631157767,618777412626,567208380456,541138992,557313,258] 35307386066698654309739866830038193694657346504698224817748087717277716896714527413713528526217020425572191942258132894912877841093023974296475522866028737628353302685922,
row (b5[5]!) [635932147719,687530346521,824778523668,552209629256,584386281484,558748471344,567640193042472,263186,132,513] 1039058960886804748058252298161060057761068163596182755082928417534616638915818584986514873128126159607976109683283164299622963967435066325224,
row (b5[6]!) [541206625,604278809,584535056391,805376018,539049996,567271362594,558616477716,687464319024,538189984,132136] 5178311478120720698794928992805909348718889431168656509536664491128500308399824903503312509746506968431251224503442492530187019897601451281519905792903638646353356093669,
row (b5[7]!) [688136199,570753162,604278809,545423380,554321387568,824735451148,564341661304872,539100228,269680674,393296] 1049571940953304429224448739072713667902009598823108417100053223876623376229062270686819841987520950606054293152652130478677819332333109010663,
row (b5[8]!) [604278922,584518273049,841981435911,565492709376012,545407073,567624152948754,687471626260,538054736,264260,0] 8825074425616934331345487053812572069345792453620070071690315315748608642821060217794327231748765773561026545365075234466395409742536307628692486377,
row (b5[9]!) [939623444,553947274,558547124231,276102711308,550997401618,618745958425,565441169788968,570695760,528704,34] 8716258291297486629316107644656987861074076162849648799328087412778214527059205412690300056082048162254762692867528810274321569817540999723096488175,
row (b5[10]!) [822224993,570621959,539365401,525360,554186129448,604243088,687471659044,558647808018,335579148,277193236500] 111917789621030450331920357044255813156980700117944914378645459011372634621738614729090899363720761101989929398719002655539063254868536075437362157951214,
row (b5[11]!) [721825107993,824778523668,590081,525632,567342598184,552180318256,558647820295,567640193048610,18444,147492] 489100728091099867162052687921575262436559685281507653157848815592745000919674805301514714758247889837972720720188672185295088266878340348603163028087597796965792264573425880111332,
row (b5[12]!) [839002192,554045537,618760667143,565492709376012,67604,687464321064,564326641508388,554252142617,270354,520] 98721958975203865595226385642624506709261227691439742042055512196748560887448449625806458549529115775146142032213814781895446962667336176330719008102630,
row (b5[13]!) [809642032,604405785,687471690770,570507271,580819300192296,572022149154852,539164684,564341661311010,327700,0] 495195896296417252462069809514543925851097185825227662731191559996350484530355447796682546100062638283930736792010599164868610079207231832878865594752011032836,
row (b5[14]!) [756186908697,567371964423,824778523668,538198082,541328528,565432579866660,584451115020,558616350768,132,40] 514679915672233283413772151430278824450849271447887420635205377450303834658655530755247503940441474374646166224577276799885736248608626879779443702891908110356014705357690008721673,
row (b5[15]!) [872452121,554074119,144802836,557074,554320332848,564328788992034,552188645416,687465381900,532672,276956228] 81332073486483823095011400237478403245046598667940044586763809743968799832879520659096353363207987921253060801595758680110626991333231070162812653754634,
row (b5[16]!) [675382290,618880077849,833425031175,513,552205419600,580818233790498,584451117066,279323936808,285376584,12] 79132760897341190104280335003835486563950633914821158723353939272520525368136711707657489538309332938857993112885299970320423901508816554980324811997470,
row (b5[17]!) [859131938841,696120295431,567340532748,257,565441169793060,538185808,283635683346,604020756,541212682,196642] 674110095050020277817548749958444402357223013527714815999534936036301077449704761542980411338048737737615444645369682627402451514597126326608080281961393815843,
row (b5[18]!) [939610145,554321543193,558681425956,551131684930,565428284891184,285279274,618752262151,553911308,557074,132] 19316870515529571507635310211849563944291243004793299141704403501991084153448672353646848992934185166211122240534097116846321,
row (b5[19]!) [545685588,756184813593,824702960652,584392511506,567271366663,526384,551114901600,554320412714,272761928,65] 23087090759785414321144680870995757561127306611309232955663238903693609010317938960253898205179595174560748328064758996562188,
row (b5[20]!) [570626073,671432746,567371964423,554320412768,545326128,824769005580,633602301789204,551102324802,514,264228] 86599762358799704602476497288607277633448563989467170480627010840283243785683307356731487298821177466435492548126913601638752319680679250637822700460332,
row (b5[21]!) [704987143,552205488153,541458474,824769060882,580818233788452,633602301789204,564326641532940,558618444848,0,0] 23929062737397713301948815665454508873939996611218606974927649258633464320217989440038056377976618935427767834489374323624507513133,
row (b5[22]!) [962141917209,553848874,584468013063,618744938514,565428284891184,538189920,558647804948,541329552,133132,33] 22787282885637117811743206410258498957856692633111153090657649552610776621570545902749373637582462572966561351735705794156853,
row (b5[23]!) [554045538,545603591,576,551005786130,554186121264,824770102308,552205484057,570688522,687471625236,270680076] 6032734817746102086359828923992423769674901176754739385957699309034632762233094789439075582479883803910448031720438326724564936958563536791138848471710280184600949046
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq5 : b5 = d5.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified5 : d5.all (quick 10 blocks) = true := by
  decide +kernel

private def d6 : Array Row := #[
row (b6[0]!) [620929031,805406745,584400961548,539365409,572055419424786,567631604155440,564393213464586,671351828,258,72] 1213946094768059830844610555222320286712147074251771866298685253840070781619993240614392581615634605361043582789148280071268401139548956983,
row (b6[1]!) [673452057,541459498,824784789511,567212642401,550972246052,558681456660,604274700,69680,570704064,258] 488374365260166379669324978104123583306110424188635099512065126961458890637810009269544400856214166288467962334489501734608077960693763638649871219337215899743742630834530,
row (b6[2]!) [570819660,671367210,805441618,538185776,541212769,567271366663,526372,618745987097,558647871508,270528] 20723268202922829334237138411011522834220145568562034135474101894061235570566721681471610888511296606023919933874104756669479447623989756367615631032681,
row (b6[3]!) [545653842,805449825,618752163847,570691609,537962516,671367240,541360320,567206379588,552238989348,130] 9565038692455403711062256964498370016166949249817558564778861962206423418477068767612983349872779678382290117794489796965015170417787925267860173162,
row (b6[4]!) [570819666,562926061665,567271391239,805441561,551030925332,671354928,264336,552205426756,604250148,72] 2318573218649642864867130655617746449949259608620290700030154576253836431394434032058560234274404305281223873892490270721663469740896619,
row (b6[5]!) [675577938,618879035412,824776376327,553914440,270496,570753049,552188609548,558616428612,525442,196644] 19937286913155113299976245170543592726831320155784548470368405426652212256542865272851030596154021511762719121879404,
row (b6[6]!) [541459498,824843485191,671354905,558482162708,551106463780,539295888,604274700,540804,570703940,264352] 472141678415275008214603394969987013470444408040921995973211779990065072391000011039496608568336975012564139531236948463804555445804175545004595508503864921406531946,
row (b6[7]!) [541459538,627350601735,567206350945,824770072601,551102332970,687530360844,552205484052,570695748,136,0] 879483995065774156900611672722162829525531865483312490903264465946556526613582609804038463371880794778910094327708261955275014431969205744599566870891,
row (b6[8]!) [679743570,618879035412,584451231769,276957252,824784815116,567237746695,285409316,541329568,526384,513] 1199784102800575493001083746169086662745742088882110409319059792291276150210815376576892032897443045578490504434083669553790202640159526447468,
row (b6[9]!) [567339454506,551131695176,554388586521,558547124231,539238497,805388324,604258316,557188,655380,266376] 21831236338794063345363471071349541672472501733222244193292616355548244460501456458230363341396367424172212405644480423935904463627737049734896737362443798292378194722443252242804,
row (b6[10]!) [403744788,824786912268,620895567897,584400838663,554321510448,671416356,276959312,545554500,528,525448] 66575056638470634694388213111974778238093780432339135661990036098699503603345876516578426669945614364638890310459492726571216834732596954961060372259226022447544103104896,
row (b6[11]!) [281167969,618879035412,584400961543,552239005721,538214466,805376048,687465373732,532612,528,541204560] 3093223557553546947804266468156675078890434291859514367589013499287179538540187759981882671654837901549432366837857666056711950881118941918215921823446495627,
row (b6[12]!) [549603425,618879035412,552205484057,824801574919,538183748,570703938,687467470896,553975844,270468,136] 1315892241460719877719592278923820049252987418502955275448346083918011876390526258790754503187487096188683042370332605751845188723621857620364,
row (b6[13]!) [558618527841,618879035412,824805754905,584400838663,513,671416332,552180318256,541360208,567206355012,0] 6575141650528744937484909785431795606299930539128846772918983991815598542756708346640966146532123025762104033999440441565903646745300856232587075547192010756833465618807,
row (b6[14]!) [604278809,567339454506,545409121,570695687,538198148,824801566740,528704,671156236,539164720,270671952] 95321145815153737312130126586528286979619579452272849295261492856455673451298264145249875984547465189590980552913572999050147058809474052475045714736468344,
row (b6[15]!) [574947353,552188649569,618879035412,824709267463,551106529348,545394768,671354946,567237869580,258,160] 1378412008622667826830831372816993264269847236436095373400646426001326239152718234344103822549455256643192793373304136776237970980478367322489,
row (b6[16]!) [671420441,554454564906,558631096417,567212703751,538069028,570492940,73748,618745962544,786592,526624] 166094371571045457901304325708072234100862486787437292685139620112254873862623525071661836519379673246526279888128417633145777687708024,
row (b6[17]!) [608568362,545409121,584400904199,824835084313,538189844,553914528,687465373744,552205422672,327692,66] 2390598803726776890329662085679260065986830289718371810973028526903999212307421332617795869457224449245983455142507262337,
row (b6[18]!) [627350601735,824786912268,554454564906,570691609,551100284964,671383572,539238468,528,335679536,139330] 1423068985167262860050746823848267831138018338292091167302934840816107596152083770308897435122999122543073617797468392112745748252054207465857,
row (b6[19]!) [696120295431,824786912268,554454564906,584388378649,552188583972,604250132,302125122,538183840,540740,0] 847061213647109117009153671274307285049355590736534455167305876307416684721668822476757984979115042754393293917495091506267083735912187512675054394759720944677261,
row (b6[20]!) [813844548,554454564906,584451231769,551030931468,687496830983,142705684,567208476738,604244004,526608,0] 12112385816160725189435822743190957127626429159116943246646644322069345261848241537160365942793498946318348559566750498327194411682184338722831610254,
row (b6[21]!) [704970777,824786912268,554454564906,558631157767,135240,553787460,539238436,272697392,604243988,525600] 7164647025670560719757384939719480912588899665942968468756475019734790217822224686177697925144500200558916335868786747470941153166257816008176300097367883306995242004838,
row (b6[22]!) [839010372,554454564906,545394785,551100284964,618748084249,687270313991,552238981140,278540,553918530,0] 12162333784034387531143620849695615587147349216555014193959268502922882537153532177945198250378911412013769896900044680436608494687763623931321293159,
row (b6[23]!) [872550425,272779361,567339454506,192,552071151628,687480053796,584258226196,541329456,545554439,525576] 2451120291257294456244187953612566488883219706761727922108388142871081689605866187447475184175464853455416910452654905735
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq6 : b6 = d6.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified6 : d6.all (quick 10 blocks) = true := by
  decide +kernel

private def d7 : Array Row := #[
row (b7[0]!) [569486942244,562911395937,604114969,283669217287,551102267434,294932,285376580,786562,655680,570564674] 2355128100254582176716984121875742085454159266742899080860405824549207175853679696067547619742607616238091973237384083846243415687721359,
row (b7[1]!) [570819668,569360126049,687496830983,554386489369,551114901540,805503018,604246152,545523856,69255180,0] 2489117058439568035409831386823266592797762276416919666023912639820699496583203951368761173968382977120586596458961913567736873574444341234239910,
row (b7[2]!) [569355935841,554454564906,824835084313,285286407,604274836,558482133040,551165263884,270402,655618,544] 1491543016234089847048106540947620698967380326149253854949170536668574601636160417635140610295220313280184736696780878713497581170633761423726,
row (b7[3]!) [556139592,687471690772,588746197017,618777419783,551114838058,805502988,545423440,272777282,270667824,0] 19794949135470503760141675305431039106771810242886417405923514129781411305340286325582825773918437324626554565478578578387799522702378194194818,
row (b7[4]!) [556011617,604374058,805507097,558647885831,551106512916,557136,687480053796,554386464816,167839756,258] 2577206727919526112563265768785156669903025707367611058644401624726499562453285173045379084558553813245795132587758399865,
row (b7[5]!) [623040954393,569355935841,285409287,403744788,687471659056,538247298,824784789540,80,545554564,557068] 281683914542399135157074109010213763666010321555787080792371481027552494172655224543048774334930679435293499121201756615087305090,
row (b7[6]!) [675610666,584519327764,824801574919,272697369,556015713,295104,285351972,558616428612,589836,538052656] 21957637671847825943352353972656900409620473892228200669206635413324139040207049540342591511135840153772711124905445893588677008,
row (b7[7]!) [679755873,569486942244,309374029849,618748067882,584392572948,554321477712,327687,805441602,537968652,0] 13061397488587073267810027524959802681076202744309068382929333722019384899565743626132670247751288552800396487049821840306160627950862503801788707216,
row (b7[8]!) [569355935841,541459498,558647951367,805376025,525360,584451229708,687465373732,604250132,285347906,160] 20062229235023752032342497073581963430353984743887416698080942289421178586886935745098036567939170166008047965108230292749443189718075175848183316230517,
row (b7[9]!) [569355935841,721825107993,618879035412,558631157767,564333069287460,335679536,302137416,786498,12,516] 110195587900842244827557853181463303232737258436295983264947184246521968586814183978322675348469893005365119284364090728367652788878432031341690377413642599,
row (b7[10]!) [738463786,556139588,824776426516,343733735449,558647885831,584400900168,554327672880,564326658293772,0,0] 2367194760117269710240177384850337517479232509918511206339223285297371497020018203898227141792454454536355965608797092760957114891923848,
row (b7[11]!) [689677832217,403787818,604127239,554321453153,558631125058,584388378642,805441608,525576,540960,49164] 975486034515332905196366920706310326420696798698746653554734521790774844484400271588820398828534052457562666834466947185391901096,
row (b7[12]!) [673468488,403771434,558681440263,824702963737,584386220112,618777298956,551106576432,541204577,160,528] 22549943891666954896294570369940207838906852402816204426474580046017308399043056656667873044895109139326675917964003656618871163,
row (b7[13]!) [558236714,673464388,558647934983,570560592,279340720146,824784815116,618745860121,538247304,276891696,0] 190227345008799930494930771738997608663677203871386612609506266405861954401142396092033579612705023134882346687456143792103950003536259,
row (b7[14]!) [790553,689627537444,618879035412,584451235847,567206350945,551106527300,545423426,201345036,294992,48] 22803995932317287383454951335056201580595080276596031750716473502308122106949582828307957565574346705718163438026198891100139921,
row (b7[15]!) [833362166802,673464388,554454564906,584388249625,553844743,604119060,538247204,163912,270581772,295056] 6547829276762077307623419161003215036976375835845281442908014074338293453380724449064989937072733816402207905324848663480937820458394506378984495692059275666,
row (b7[16]!) [541343786,689644310553,584392589319,558616380436,335679506,824702976012,554042440,604246176,525448,36] 168293759097045457155752447133507634048033854018274578840914129712802951407252705270673098730974902170699668092454233513864909323661751912025026156476279959934,
row (b7[17]!) [673452057,352456746,604250119,824776426514,558616477716,554454550576,551131693124,73764,557068,540832] 62926784243818275592434376670410726240316661514294682501519152291938768794042580027368136995108310581978757066678465859388963033471,
row (b7[18]!) [620892202,673452057,541335649,824784789511,545554498,584519272460,564326633115696,335708180,285409316,0] 172313400244731554160785912191841747327680549673885544780273349563318686030776169611724242254958206434207139920642945835282482196085646630728069,
row (b7[19]!) [822218849,689677832217,403771434,151068679,558618574896,142673940,618745987084,541335632,557074,525600] 11086420931615308417830144717306789030369868437899200208280151618384557570842824181837531783559688871620021076398406807930530522940338579,
row (b7[20]!) [872566826,554454556720,687465399308,558631157767,584388315161,538058788,276987922,539263056,68,540738] 249565926492620050325895393443382859165071836822913514639629568078591480332394298083246726696958755197,
row (b7[21]!) [558170154,738467847,824784815116,584400898120,552176091161,545653828,564326633127972,66,302125074,48] 23719003544754225493390983520508788654891518342989827173525447829212219627503089422740794906187572733382591279858052,
row (b7[22]!) [691791792153,822280234,552307068976,270480,558482162708,584258240519,564328805769234,36,327692,590082] 2238956548941035259133347182030550500646781571103548165817348213774545083851479563621773476503479443012006290,
row (b7[23]!) [547635297,704970759,571634425890,805373977,618752262180,564326633115696,309374042124,272826386,40,132] 1608061092282880514284665137984273660315852019403145264502067566997051015307371012917361972546202516772784924741932031948650732085074754630123
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq7 : b7 = d7.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified7 : d7.all (quick 10 blocks) = true := by
  decide +kernel

private def d8 : Array Row := #[
row (b8[0]!) [606593,687496830983,560778580065,588746197017,525324,824801562642,279315548208,283669202964,270680104,0] 288737777412996741598161149366058839379479577161292922007710580263671563140550735957014700708141016642962333197661939930279749202208756214,
row (b8[1]!) [575013968,704676700167,343735830553,547635392,805405714,564328780597296,618745987092,136384552,264,12] 1610685700056640347936575948789453146515729757961362290607064566280595403566652707509621202486646695663668994984139252289667645050233605460471,
row (b8[2]!) [805445729,671354905,393298,618760638506,552238974004,584392523783,545523872,541360320,567205300300,513] 13540280553669389099637797033697619706156121974677837653010463148052939662848415034176103855121202813420165519483138989418707891633082248770894168425,
row (b8[3]!) [558616432737,824770072601,671416327,538214482,552306028592,567208509482,570704008,590081,541335712,129] 13615208621810367386741889317305029956545206523415770434242421817601995387214295265457268144477261769002702400465021337375028902605674433397625170314,
row (b8[4]!) [570822738,671367175,567237805132,554386489369,538058788,552180220948,805453866,558616477744,604243074,0] 7428386488911237674807400518256829011989595827230075929221276750773632610377083616257518022724253684745047694500386481305961,
row (b8[5]!) [939601968,558647873618,552176091161,570703879,554327738465,567206347812,604242964,551165247530,192,136] 289510345660742823439730322309695658893825726600163884401971246924318,
row (b8[6]!) [671371361,551165247530,584385179730,618745987097,824709267463,567212703780,545554562,539361348,129,516] 1637435555676346789761802005462748474615907032768797622399912177999961566423654311103936446221441403237708854329152638969130538145919500050807,
row (b8[7]!) [584455424025,567206359137,618777427975,554336190506,687464335396,545391636,552306024496,538189984,768,0] 13860668864734679708347741979422441523727996878001608940693730229176299330908541742856853320362208396309412678270898875610896332058748366368954571146,
row (b8[8]!) [809664594,552188653665,553943047,550980620330,687530348569,558615429140,618752247856,570689608,384,129] 186848610123013243009690031010933964700680775155329630537055672353915258752311409865079470069400403673088399,
row (b8[9]!) [551131689042,824818343943,687465336857,567271359530,541335649,557440,539234496,589844,532737,285345860] 13721208709785113098149581032928025646929739991203205057503394446575966538199388120149582186438750794113507299426935860406002573353536922334028861301111,
row (b8[10]!) [538062930,318963719,824769056810,604373017,554327752801,545522818,655618,552176091208,570753044,540708] 200164594379774894919277779681760147679411870478263566159897513365990316083828876246225594221307337507528739214179857767072665220188711,
row (b8[11]!) [604389418,805449825,541392921,552180285508,545525842,584251940884,567237869575,132132,671351856,525570] 24030709432373941323586351049949966724303222700505763230908296705191590764872630362151413883332734038312963488540533932288934250,
row (b8[12]!) [822216801,584385179730,552176091161,618745970724,687530354708,412392407047,541335744,538214468,532609,0] 187565328508876146700992339477021878948349928469996148788813325628474534253608555642912146581155853619720555,
row (b8[13]!) [552373096473,584385179730,687465399316,567212670983,545554576,554336125994,805439536,590084,525380,72] 22733939556401671330604273053154856849576032772035675989406557881050060385420631112370949730322538861504396523180084458291540440373015071,
row (b8[14]!) [872558640,558748485668,567208446049,584386281497,550980620330,539100232,671367175,528648,294932,263328] 1214980914171725804643638235924496748605696076571879488295630183949689356547766273577748873921149538704306720,
row (b8[15]!) [962148220935,567206359137,558618542162,554352904217,285344836,589860,551165143060,557248,526593,270480] 9254205094415704962354401317032578699247400650841197227025996805278984006828831265,
row (b8[16]!) [554045482,552205492244,671125529,805470215,545407044,554336127073,584392508498,327728,590081,538183692] 14462576372394503318139258510864607494709266100419299700135778631207827661754732662597607495080113289312544506428900512328223,
row (b8[17]!) [554045482,612417543,554321477657,824770135060,671367204,551131693124,584385120268,270528,327816,526465] 2293006037570591712084569711050961888239456607623859217088155858706499480526675591472765671842336,
row (b8[18]!) [570822738,679804935,824784815116,541360153,567206412324,618744817684,552180285508,525442,285344840,48] 584637103289999855149415375116565771120772620054569050209736135576497432480398183565541519906,
row (b8[19]!) [318971911,541458514,545525889,552238977049,671359012,824770135052,567205331012,589844,557314,538066986] 36328442881365870419000147299614443936800787579412400091487494607661445985926328775153828642776079843636212746752800173527173160770589966242399808590219,
row (b8[20]!) [822288391,302125081,551232292900,687530354708,554327752801,558615302192,570691714,604244128,129,526348] 3855551242398629481480595429030006140057439929868755088571772744001407516256792712978586795730587012086412628889739157635435,
row (b8[21]!) [704644190250,604381191,584388378649,558631096417,824801576972,554321387568,552238973988,294932,525442,0] 1764816795491686098603990155038258275349956721268851086238351223867636725684917607904917281251589494516145752296200556,
row (b8[22]!) [541466721,738476074,824770072601,545522756,567271391239,584388314194,526348,551100223536,73748,295056] 612311275677634596354121891056301326319172599086515168102830934323984523430236865450576108159518771183818566504737262758434,
row (b8[23]!) [281167969,551232294954,824801566727,671125529,618744909872,570704001,553943176,541329600,532546,526656] 14435466982012528625228868811063008867647578565701394952849767354727804042250399133496292335011573570027350488264713916788203930315943239222568108455
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq8 : b8 = d8.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified8 : d8.all (quick 10 blocks) = true := by
  decide +kernel

private def d9 : Array Row := #[
row (b9[0]!) [281167969,571566326826,805502983,687496824857,513,558615367760,618745962532,557440,552188674120,69680] 206908334398655230848304370533972113849423846124895577644560421515181432336124308793005399344996030053184054230626548760560164524136878,
row (b9[1]!) [281167969,584386285593,567237812231,541392938,805470228,671162404,604373040,532609,539231312,538198082] 56622062584789006703819712482898131143553172928875780765141782709315328398966714365701135742021881602785556195886115728155212104461417827805579,
row (b9[2]!) [608469138,553922657,412392407047,551114903594,671125529,269647892,584386217040,805445698,532672,526656] 2980683318867536509420742168188846064839677211109481939624624970115869200697899676417436691028961544805137612250691613068,
row (b9[3]!) [570884103,281167969,805470233,687480049706,553943169,558616363044,552172916808,541132848,589844,525448] 50019662156698228212688561651202396169068828756253392995311798505810803103109648786924923077708646362538301406933927872797333287482,
row (b9[4]!) [738476074,553922657,570689556,554386489369,539263112,551232276516,824709267463,558615382084,135248,129] 10101398871701393103278137187328582572864564462140805093892304121438536620659293106611610093683179113019,
row (b9[5]!) [554327754849,805392426,618745991193,567237812231,570704001,558618574896,539295756,655617,538312770,72] 440758662267712064362302036881191826069246719434342402645788677175962060909569621736429437723101527754657862961384729777814175530853241387511461794961210475088,
row (b9[6]!) [554327754849,552209678361,824769073194,604119047,558615367746,570703884,554041416,671352880,538247328,0] 14960024450049594069714197421434561777645079808299091615280188841298547533983613347792263676358839589257465913533515408397737686887973472468093538679,
row (b9[7]!) [539365401,687464337450,554327754849,558681456647,618745962532,132162,805380144,538214592,570703884,528] 25596090154498066360001579271820736543981596331659610739866682768679103880598723262032258546414350105348895885405967525898883665,
row (b9[8]!) [809650248,402739242,584451235847,558631096417,618777412620,277226754073,567212671042,671351856,514,513] 1596257612878252897460489224571331970968754860044329095643908381710643530392883210017693596876468055504034372268418,
row (b9[9]!) [539394073,554327754849,824769073194,618760642567,538183872,553715748,671354952,557376,545522820,49164] 216163675872112585223060957519551897647245172162086111363540956070258591438193645093047674227430751341891139730031688208373445847802407,
row (b9[10]!) [839000148,149601,567205302314,618760667143,687530348569,558618510384,539361352,551100284940,541335618,0] 105027738661991558947781250732526693364883841595331097699818349149498599200966787088125305864925557444543234141446700,
row (b9[11]!) [939610154,558618527841,584386220057,526408,567271391239,541335618,618760635428,551131742220,263304,48] 21208966279810387538906975249589985924808585047883915426070633145576704770697420949545520,
row (b9[12]!) [588813240345,545542241,687496830983,276973636,604114986,824769036300,526472,553975968,263360,538183760] 14019312049446801359756072372607439750863590160883903644254420546587607185284882235422509399476712522031372201077660911136917831186890017130893,
row (b9[13]!) [805507097,671359073,584518279175,618764829738,551165249572,558615396418,554352910416,526348,528,264240] 220039093113824243707299989746943880341735505196134357094427780636343457822732963393875755006914563723750055746582460475390438520875377,
row (b9[14]!) [623040954393,805455969,671358983,550972244004,545522820,584405091400,554041386,539295756,295104,67632] 3162247785064693149999597863994068913424609780663123987795040332530138236012950862445018195040160481274741239461370855824,
row (b9[15]!) [691791792153,618764829738,805455944,558681341959,565425071013924,584386281484,264,554041441,513,163908] 379374219804213303374827646014837387371338790609722769219625384283847119099423238655805898868715425709168823833051,
row (b9[16]!) [551119159338,824786912268,696086773767,618877980697,552172945476,541335681,584386220104,67632,528,320] 379990418021962754564785469276816199092541092782764564902679153625625333346934902951451514635821905258659627340144,
row (b9[17]!) [813844577,671371306,584518275097,567237869575,541204560,552238977072,269551652,604143628,538183752,129] 3207638901613982200208301231860132451936730560154939438502226352154560816560195481183270371197895364321998814281973743984,
row (b9[18]!) [541214817,567371964423,618764829738,584451231769,558616363044,824776396848,671351820,525378,526528,264] 1899410067257750533368803086706050838438076787092000712072773911884301051926947711960023880649404235021157747892632716299730944853010896933411,
row (b9[19]!) [704712729,552192843873,554453516330,558647934983,618752264228,343732699148,567205302344,786498,513,258] 3227812728808688718163236987980033048068544235385214199622349820433772405744051389816852828634422939797829588276570247716,
row (b9[20]!) [859131938841,554327754849,551119159338,558615396420,671416356,618617946119,552306032652,72,553912449,0] 27162524335591041207653846941511706189861263570758382863782814533631561628236668800759244003571343617496519935906327527283511845,
row (b9[21]!) [554106922,554327754849,604119047,584405091400,824801562649,558615367746,687465381924,49164,514,525600] 3232856186209512411792132245801264151570707142937804469672587911356157936004293482499764200339582314803406207745031277091,
row (b9[22]!) [738480170,805455969,584386217028,538312776,558615314468,554386489369,567237812231,552180256816,67596,0] 5485215356070883890602239287297301324284276625435132232820480467507834988486032685914203429175429669,
row (b9[23]!) [872550425,671371306,554186115120,567237812292,584392572935,545409121,552172945420,551232282660,258,80] 5468127455660974947291834852124795831320239112501196988454530460726204222830772656088218046850009636
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq9 : b9 = d9.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified9 : d9.all (quick 10 blocks) = true := by
  decide +kernel

private def d10 : Array Row := #[
row (b10[0]!) [962141917209,545542241,584385185804,567071019050,554327769168,138485808,618777419783,538183872,514,320] 1852818678354994568119449459730692577952098565905438762174140189603383513453936160001742375768614,
row (b10[1]!) [829096527897,567205367850,570703879,558681442340,618777412620,687471690772,538183728,539361360,72,136] 40498527614295555273031320741291120525651311058467390990005048944751589434784903452826139569901795816,
row (b10[2]!) [794820,687467479082,554352838681,552306024468,153191436,584451235847,553912480,590081,538198052,132144] 40506904499921071294293275532877614925954198887377196771875072252213428298334955302657801837070070320,
row (b10[3]!) [538120234,687513608199,824786912268,554453501977,584386216980,263328,532800,552176066640,590088,540708] 6770815057661899160897883838355669007512125569951449443043659166268910054752330367426567304269581400576858454339059258866714116987341376,
row (b10[4]!) [671432711,552205488153,824786912268,538312746,604250272,570688648,554186115120,540708,532740,270606356] 1935135649895867903796491497021544865840088165210726230234713543597118896192132034816551303663009313176887864506335450563243844249788013531511,
row (b10[5]!) [822284330,618745860121,554327754849,412392407047,584388314192,545522708,687496824844,539295904,525448,0] 40542377918029022507849109649554847137852880774917555707958997734200780894940554411118435231887217026,
row (b10[6]!) [872458260,552205488153,554327754849,584388314192,567338409991,687480047652,269533196,538183816,532640,0] 40549791304076215439577015472594204126112240496280004905287526541543399627966562271585036353405006380,
row (b10[7]!) [675561569,553979946,558513602567,402690073,598411486240788,805455884,551106576432,269623362,590112,514] 40575210399445933267174770985837190978646680032677337267645353804546344859164433234293007999090536937,
row (b10[8]!) [813844577,552243200025,554336125994,584518287367,551100223560,687464318996,553943232,604119076,49164,0] 47088399064376801034743747112809204156399789846196799271705697668677857163647460367476614904572781313212978,
row (b10[9]!) [671420441,601698148359,824786912268,618744913940,551114965034,276956226,295044,545523872,539050020,516] 395670900168728734522993862896221242171528367199551573646040440728815050914903571231490301670797949917590303492644,
row (b10[10]!) [545591442,620892202,805445729,584392572935,554336157768,564461851164684,671383577,539231252,270664740,0] 28007622619430586122634890106269282453986651549666269270461077653111428598288819152246834284608829522228628631601196275050776973,
row (b10[11]!) [671420441,822218849,554186129450,604244104,584518273044,545456135,539041828,551131695116,270496,263216] 47661773788069219288339004169179270212906242610491118581570414213828047030163957961521423381105479242891664,
row (b10[12]!) [671420458,604405785,554327754849,570621972,580819300196388,824776409095,538054722,552172830732,532752,0] 3343812247669743873054741807313808500733046575961601366078597643268199549618138714221972159591301837753017533126775849336,
row (b10[13]!) [704974873,824786912268,604372999,545522724,551114965034,552180253776,270667824,541360200,553787458,20] 5673182235579660997697597941864035825159449314618717456507168811313911657969409668846162184499519873,
row (b10[14]!) [567275553834,839057415,545409121,576,552188645448,564326633127972,554453501977,671351856,276987924,12] 5699026814781999473541121730316628287655031414437789404283883932084462871936786417215978110135417209,
row (b10[15]!) [545591442,738476074,567212642401,412392407047,550997409804,554352838681,570557460,552172920868,768,258] 47805117458769237812000917064502740316630982660282872535673567447815415205044175685849020453430354629444141,
row (b10[16]!) [939623444,567275553834,618777430028,541335618,544,558631124999,552104661017,564326628925488,269623376,0] 9581987308170220667724377837930114371756565496897807165925757664726364756984372,
row (b10[17]!) [809650248,618794196999,687464321066,584392511568,567271359500,558748501012,552104661017,525472,258,66] 3369475155027727706457790786935969222385515974343650837323253247075773469224898648421864587784993405618343278013451825701,
row (b10[18]!) [809640033,352456746,545652743,551106447396,552205357081,567206412300,584385185864,655380,604111920,160] 48091804828700480393752706576185153331629103865093162406868945403259625823182538603716771784163206080809358,
row (b10[19]!) [809650273,545718292,618777412620,687471640583,567205306434,584386154521,552188674120,550968049706,36,0] 578796945932931040290538377072544305690734550631266577270799317156851027392468401287740,
row (b10[20]!) [813844577,584468013063,554352967705,553912356,671131668,552041783344,604246145,163908,551232276492,257] 28515313663985442377011692780519185516498308475564953393339861596021776237866967957355933765161008800309896996381981961452573070,
row (b10[21]!) [813794324,570884103,539234352,618760638506,302122050,687464333324,554321477657,553787428,538069060,72] 2867852659333021179339132112249314924029321176404907627413718974917674229630953040378723625795176663169353979671100,
row (b10[22]!) [552339574809,671432711,558618527841,554320461866,277163876400,805445652,604111884,567212574756,544,513] 2000632548262668213146573671548520153710132534026815199101025858864793447054106853395504014518997289299093421400527856934683211898728372908404,
row (b10[23]!) [704987143,558618527841,541458457,824835090452,528,565432579854384,604243980,550972229668,269619272,288] 28473006067948285625494089902719186067587395992706531258555396857206544751134794749636500850324565251514016839404686205030025600
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq10 : b10 = d10.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified10 : d10.all (quick 10 blocks) = true := by
  decide +kernel

private def d11 : Array Row := #[
row (b11[0]!) [839010372,551182012458,554321453153,590088,545456135,565425096171540,687467464729,554041356,132144,36] 28600982128724562019216792243872012178009624555919878549840236253323045661384881426627933009384743719447291840911671595171627381,
row (b11[1]!) [756191117319,554403234858,558618527841,584518275097,135240,567237740556,538058788,805470228,526593,258] 28599928833031597398954113343214012481360163239965764163662850443129439604617934117599525430805405592574210716430513380245948806,
row (b11[2]!) [962141917209,554403234858,558618527841,567212703751,604242964,539037744,584386220104,538214536,12,160] 950129756078523527123136852536191176393265341922960223029448618179601484445169967901651243105592160647,
row (b11[3]!) [822218794,570884121,558618527841,671358983,564326633127972,554320429122,552205419588,604028940,73748,0] 342029255190857781686430395141725799222021651690944690821673015381230220995191772998397698617074544700440968,
row (b11[4]!) [570820692,675610666,618752163847,552176123929,824776426514,545522754,567237805128,538198052,147468,160] 47705348082595940692172319450859444968277037140244176076244156757954700964396279308997268069542369823328,
row (b11[5]!) [824769073194,679755873,618880077849,584451244039,567237869580,551102253104,567624119427090,539238532,0,0] 5801341480123681147379833679833534841045888414053653842369811674618843731755241525233780530004451932,
row (b11[6]!) [704676700167,545654881,824702963737,552180285524,541343880,618748052522,584451231762,537968652,257,192] 77844138321433411438256970834363650028068020577466534377965194912314480597784751865574144473257793381826914904,
row (b11[7]!) [541460577,570757145,604131370,558631157767,567078357028,294924,539041840,551106543696,805438482,655617] 55075634596279165911531386562083769587473676794526968361574392090512787834785940205977648856230255953186712039186411633005,
row (b11[8]!) [608569369,805457962,584400838663,567208452193,551131742220,132132,552180285520,671416368,263186,532546] 49310226104935660912263199377902643379200194085110982432473707493551233044411289131812258855976040172435822,
row (b11[9]!) [545411169,809697322,604375065,584400838663,567205306436,276891684,343732699148,539263056,655378,525472] 20268391948153106032295494807311262456695095536702866427813609830739888237750418973688852455272978596330,
row (b11[10]!) [567340532748,696086773767,824801562649,551165251626,257,570557512,554327801874,604246064,526608,67620] 29234542645166766125229375102668732167684729239590358315805644315021586814886918965507943931261597374901833921188378168815151484,
row (b11[11]!) [813846625,618880077849,541392938,567237812292,272761874,584400961543,687464319024,550997409804,72,514] 49668585315834142199645024763395017592534867486976638993401718921483847111128549437965476169940010155753860,
row (b11[12]!) [584468013063,805457962,541460505,551102253104,294980,618643081228,552172855332,671359073,540864,532609] 29405229346892995468573967801342231255548396217320922084411222356458721748269048228463777024624948342856956134859249297235571235,
row (b11[13]!) [545654881,551165251626,635932147719,539234329,824776394800,567657372917778,584400961548,671351844,68,0] 49958124782715887330127711527814509244229826632313526607579378956826074926974995587062906242632707658902052,
row (b11[14]!) [822222945,604131370,541460505,655426,545525889,584392572935,564393230223372,539263048,269553712,81956] 50047994611221099167673857345547907669822952491172620066441701925319189331180050973616844615139561043984942,
row (b11[15]!) [541460577,721839792135,551165251626,545554512,824835084313,565432579854384,260,618744793100,540808,66] 248180567369771466793484736978637061209782208005650452028344428248394783466549467640923514676841693009104765472876326574278538109714999,
row (b11[16]!) [838930457,554043489,604131370,554386464816,552180318244,558513602567,655378,538185794,285344840,263180] 50170288120994077070465891030013012586387752446113375609033467248552545435603587898312158712080609468023352,
row (b11[17]!) [738463769,269635626,545654881,584400904199,567212671044,565492709376012,554352844818,805388324,66,513] 420858880860015399093473661715197842434157810217397608487282806322027837940802062496892334455891762951110051037749,
row (b11[18]!) [872566826,567340532748,570557506,528672,558631124999,671351844,551106449456,539164697,272769104,73746] 84870357231424484398668681758149416545190869516531313313687306557491695938315829183030,
row (b11[19]!) [558237793,805519402,538247300,584400904258,618748084249,552180191280,687496830983,558615269394,132108,0] 422061334883920275826034979308737689462727217740981000241815551116755007320005318895259454872924874143452571009573,
row (b11[20]!) [571500331050,721827203097,558681440263,404849676,551106515024,805438512,618760642596,526408,302059538,0] 422717164748812802874437510680172920825870912781871786241527137052423564904538200689577833964173183225590987788857,
row (b11[21]!) [558237768,738460714,805441561,545587248,584392458247,551114932236,552176066657,132132,302137410,69650] 6973885251245295159140249969515958284964260477945036480969641193616623963271890194355622412854,
row (b11[22]!) [813842529,584520372249,272711722,618617946119,675561538,551131742220,552238973972,567205331016,36,18] 23975975775050082527135645209492229347265344581656400803918588556016916389567016713815902499202895695526785599,
row (b11[23]!) [675561514,584392589319,558750598164,538247304,618748084249,824769060900,553715724,552172851248,294930,0] 13967732922399933380430207244685283531207678450143668686676608918569198552366178614899633660457547927747023098661431
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq11 : b11 = d11.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified11 : d11.all (quick 10 blocks) = true := by
  decide +kernel

private def d12 : Array Row := #[
row (b12[0]!) [675627050,567340532748,824801566727,570691609,572055419424786,551106527268,618744913940,67632,526528,0] 50065859796161299313635399924866450513104261012265158472546393140514504671600264532187705,
row (b12[1]!) [584520372249,675610666,824776376327,558618525793,552205361172,635932116004,272,276119439372,525504,66] 80402699286119569190616295366155989123451622929430857640573840863333306277465385050927672,
row (b12[2]!) [558750598164,584388378649,675364906,841981435911,618744922148,276956228,327692,67632,551131684882,514] 109491857691230068285393946071897548605101226875794162023077076134557608922022189245231679,
row (b12[3]!) [696120295431,404849684,859131938841,279308222506,263204,567212671044,528456,551114965004,589842,526480] 2888510408397569449485980301479414848200395053347999863680125683351865521983105671015220398530911388772001282829145244885748023697,
row (b12[4]!) [872550425,551234375728,696057431058,554336190506,302137351,552172945428,580825742641188,570507276,72,0] 1509964568985291286483070373562509562485141399673759047788189522875963073292527864256909247693508320399316251472036413,
row (b12[5]!) [822218849,618880077849,554320478250,640,545423367,584451228684,551106449426,539107348,294984,272697392] 2431029998760728671252541267386273154116664759087512150176366480286832230598850123473000708115967432755669601646537196,
row (b12[6]!) [688132193,872452121,551234355212,285282346,552180253716,309380333575,263234,554218627090,557248,532612] 582642226283590219694892672646889912592419853327868700576035700583993192094252283282024906963518,
row (b12[7]!) [339870762,805439513,635957288967,687465399308,570688660,537993264,558748438546,539238592,541343904,66] 29828573694573227675471269824430537653138946138999703533719402789196958363311074623492183222140469301756414023207709546407571933,
row (b12[8]!) [822280234,671420441,552180273249,554453502000,598410413555724,618777419783,525472,135340050,545523748,0] 50603556344268507952896177977954843626296889184828472938788376363006863980150789698967604159344286696161755,
row (b12[9]!) [962148220935,584455424025,618744926250,554193486866,567237805068,538189860,545423426,526528,264272,272] 10204295618560511226568962524704708976541830817500752452291814567743524043831846,
row (b12[10]!) [829064036394,554106887,545411169,655617,584386154521,618752278546,552188649508,550965944368,302057484,0] 46087877698556228798741932835347424399191081044967644879805085359250211367702147429028330,
row (b12[11]!) [688129066,554218620953,893495853063,558752695314,584400898120,270729228,565432579866660,294980,20,513] 117665717436732846702407823320260691934783740203286621774401434401341,
row (b12[12]!) [552243200025,553789537,551133794376,618877992967,687464319012,554186129448,805502994,278540,557320,520] 3505097050358038053237346131899954968649154992570483483461674779176531409879869409012713309577768356469869825125582649985389,
row (b12[13]!) [608471065,805447777,687530360839,564461857443858,269635650,132136,553918624,584400961548,532740,526416] 51104331849042006133166982933146889631850509362972502169865122845011375048222504612299108459482206717239662,
row (b12[14]!) [805458017,550974341156,687480053767,554355064857,343732668428,579207234,553812036,590084,526593,270384] 33128664500339499698798547027153461576903118916986820462861400536186821128861927662688798443310393146742814045688286172012559030652,
row (b12[15]!) [539304084,584518273049,655367,554336135265,567239902220,551102226450,558615302192,805470288,576,196644] 5240282935384425945701348432542556598793113308295978865006476773674091134636268693370753065704355911174145334702720897917295,
row (b12[16]!) [687498924057,805458017,612761607,567205330956,551165241392,567640193042472,584388378642,264,539050020,0] 125404565457314754136446060326392154823682279344317978235591599047748078282905448041909877446323943817761038704,
row (b12[17]!) [552180273249,554320406608,687498924057,545587207,601698142220,633598005780498,786504,272,538116132,160] 253859428565115383105692636144806330702643889075005820093103579013004140483602605743387401806445751806899824954905526389289340335094239,
row (b12[18]!) [671385625,558698233863,805458017,598410478503948,551232282660,567212639300,618748061744,541132840,514,0] 74025899613815408231694521041465007908301686094261138968855656899343008221164200365256262784331799940018932021934727576314613893667,
row (b12[19]!) [636057853959,805447777,687498924057,525584,558615384130,598413633724434,539295780,528648,201375756,160] 51328866276641697421347819356876047164397167168812413057465000791797739930885618486597867403150034561436196,
row (b12[20]!) [822224993,551133794376,545456135,554218620953,552180191280,618747961362,570753036,687464333348,384,129] 431468569927882097122370591844674537557426155399369430879797141258303149599856777430068632124014206487225088379429,
row (b12[21]!) [872556592,554355064857,539119713,584388314184,567338377223,687480047628,545522724,550997397522,270416,0] 64720397393110895919793741545187255197239423140398404786928743740228782939902872102,
row (b12[22]!) [553945284,289548385,584266620935,618877980690,554186115112,687530360844,805470233,539231312,520,525576] 1087605794660622435786968705541623372664188310908083120624242844262281421181865730497313945438104109313394138983753253741736321996487745957,
row (b12[23]!) [608471065,805447777,558748450823,551106576402,552192836680,687464333352,557200,553783362,163852,327716] 436490782088263415751284461716892579825826655775108306590847514764996044693644296889447322009262741133770558546342
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq12 : b12 = d12.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified12 : d12.all (quick 10 blocks) = true := by
  decide +kernel

private def d13 : Array Row := #[
row (b13[0]!) [671371361,579010567,618779512857,553911434,824769060900,538067010,541393056,552306032652,276893744,18] 642050322790552265139686312231966862972649574955003847957511398437168619463852479434146331031389454526905162211075179623168729121340938679,
row (b13[1]!) [289548385,618779512857,567279779847,671351888,541261842,526404,545327152,570572812,805438504,538312740] 116065263823578244475030018295002535154376900840853089870158987226317673924316514824347918057510329988069511962042337981333471023322878629770861982181799,
row (b13[2]!) [671371361,554355064857,612532231,551232245778,553783336,584385177668,844563512082444,539295888,80,264] 438927376592721218267583010265181021114247482014700647476894203597285396581795542641052470845233843030331399154099,
row (b13[3]!) [289548385,687498924057,813891591,553715748,552306024496,618613743634,584385118220,528513,538247328,144] 259546000987775501790315200576368185224882923621039672560809365707157966356142638854175805262493655074025051072663897311906160131721646,
row (b13[4]!) [289548385,618779512857,584518279175,558681424932,580818258954252,805519400,552180191280,513,640,528402] 259837218757310462192956955096595981512076899235557053518328799571772936371863628248349325773627072940559402136133449963515784532156992,
row (b13[5]!) [635924785188,545542241,671385625,554453508144,551165263884,584392511554,824835088391,539115588,132114,0] 440876388925567805645063188076685096727757293508050048055103984742964832301934768261957932229682103563431327654465,
row (b13[6]!) [805447777,688162888,558513602567,67620,552306020377,564393200885778,618744823820,528576,570708097,264] 441467044589934057226847171701657839092906730486920941492226259123861199998744010473908746253760583541353347990081,
row (b13[7]!) [738494489,545542241,570557452,554320429074,537993264,824778506276,567338377223,552180269124,327812,66] 744590417327534063163044450956105646872408813470811612917231163432678294099596427561737478722,
row (b13[8]!) [557983841,824835096583,687498924057,525572,570761345,558615380034,618643081228,552306032676,285347880,0] 74468975680539102592474428947595418924473924156520696709666199117830808330522235656820247131851924653587519922,
row (b13[9]!) [412418590732,558139584,833391509511,618760635428,550974328880,584451231769,687464319016,539234448,72,0] 442094844399444930936380663824054213629680512121990976110882891098107570803915920814428231894373448578113374640559,
row (b13[10]!) [805447777,558139584,558698233863,539231364,687264010265,618877984786,570557512,538066956,266288,270404] 442670528987060033773481278201728442807359270599717871216798844340213603537173691033217142379402456752727253703236,
row (b13[11]!) [557983841,618779512857,584535056391,558681424932,40,824801574924,552180191280,266432,671351874,525330] 443862263985092200456158749671691942825224360484805221599782951249626765394294484914719889153255366533106759973444,
row (b13[12]!) [557983841,552238878745,721831411719,618744823820,285347912,558649967684,272826408,805453890,384,525330] 10859320613751733712802055576946953098537870908189272259688169650103304824292628983159953283777547353986747985917539391082976,
row (b13[13]!) [558112865,570884121,824801566727,551133790276,671351874,558618510354,618760644644,552041791528,12,48] 209706637385561913991846486280417681080088729659113260034043471952018065727352589958109767,
row (b13[14]!) [558235745,738494489,768,558631124999,584385177668,552238891020,551106527298,272703506,135208,135348260] 6281489939907773158898635455030748071235761220964300930717502191213761419671939857047337184913119813,
row (b13[15]!) [584400906308,558139584,872562695,552306050060,276987922,687264010265,276090142760,558618510384,525384,0] 2193022046569759443975178339850968597965863704748275163369943430985110194406949673097562040425030,
row (b13[16]!) [557983841,558649983044,962148220935,565432579866660,584388378649,285347906,335708172,590081,40978,513] 115469781993195420711797340512797734869952912296119044778379315254035052184707093982559992101446,
row (b13[17]!) [627467927559,304156697,567208454241,721839785996,551106461732,824769028116,539295888,263300,541261842,0] 1139216188199873900893059675026643838468613378423193246452164637236893598152332422200669679693454758709549623296092257893375029362039191964,
row (b13[18]!) [939623444,612515847,144785444,554355064857,552238977064,283635683346,272761904,570703884,553911362,513] 353816789893494493553081809770033550115204959435805422272679829437758979109040474056062785950438052547433465060563426,
row (b13[19]!) [822218849,584392589319,541362201,40980,618748061744,558615302162,552306024484,671416332,538083394,129] 17769555905711609197945482635987814049862371809631746464868215266440778504876010621382659379981306859492910884391380347959939,
row (b13[20]!) [872452121,551133855756,554336135265,570560584,552180285460,558748450823,703963464769554,567208444994,0,0] 2438391141027155363035744009855645133001517390695045186689996326481395931965933978514595769754331851730565798409190022,
row (b13[21]!) [939593753,545556688,272771169,539238529,335562764,618760544263,554320429128,553715748,557076,538054704] 600033466577928915172245737152417913768434308423156071676323916269546243075860295570801338736477327566889895200250502,
row (b13[22]!) [635932147719,962141917209,541261864,584451237908,558618525793,552172851248,551133777992,18444,278657,0] 1022823422682646537132029236518403565574056497258221216205435830798260730255984060866390430423698,
row (b13[23]!) [687906823,872550425,554355000400,570566676,558631157796,551106449426,552306050060,263328,272703536,66] 1606856846732086674051515397944488914948882655306837877025225499680630632723758919840980358212242
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq13 : b13 = d13.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified13 : d13.all (quick 10 blocks) = true := by
  decide +kernel

private def d14 : Array Row := #[
row (b14[0]!) [841981435911,738494476,554386366482,584254031897,558618525793,539037744,550974341156,393236,270465,257] 71975588159861270365164326930744356416717781061566081017719683985743854380721998021410346324343330340568742556,
row (b14[1]!) [289548385,826982567961,704710221831,618777412620,538312722,558615300144,584392511568,541229128,68,34] 241066514003567152678129486759506379841042071401046269769951107110968328249721408265948763694958269850643423821,
row (b14[2]!) [289548385,704712729,618777427975,826982580236,564333071384610,554453501992,572089779130386,72,528,257] 689107123334514123769366925432373755854122952995627132528011028589045799832829854902454443401804,
row (b14[3]!) [604278809,826916511764,584392589319,528641,655378,558681428016,553789508,564341690664972,393313,73762] 89785751249131031802802400283400381788536421074731856921433458924732065424293288931826,
row (b14[4]!) [344202,807538785,151068679,567103522828,687266105369,558652064786,554320461872,570818580,525576,589864] 2682243034660034340056542666598768278292821001717258834114993515374312068512266810758705860607194072281328969376788976,
row (b14[5]!) [621056138,826932298764,687530346521,541261864,545423367,570704001,551106515010,269553712,402726932,18] 3238107216601238483081030923874551911133636475482055815679062720479423978163206305380410785985009,
row (b14[6]!) [541376650,704712729,807502868,553918656,618613743634,558748483591,564328788992034,335676428,67620,257] 21064064148620472119737600135194310456574530514947076413845440860040965826918424427841554143594666644597722230954513185047051,
row (b14[7]!) [738508812,807538785,279340714009,558681440263,598417928687634,384,554320406608,550905088020,40,540708] 31082280133465053544015640457873781276134309864721831773922809742630348193406994026629616593103164496514,
row (b14[8]!) [872566824,554336135265,558782038023,570494994,539017228,687465336857,551106576418,567208444994,72,257] 18693015522612956262593035713966828884117401235038517859048888569655110758089786566937131,
row (b14[9]!) [738480168,538060848,567371964423,584386232332,824772200473,558481084450,554327704594,552172863524,320,0] 33742165599063279071587903196873310765928230864698457484111971906338028259041899950689057642855680371275,
row (b14[10]!) [704925762,872556580,558748501010,552205357081,276971527,264232,554320461858,550968041520,81932,540801] 358026496181822541405639077730565594750725618140951764612948478725391837775,
row (b14[11]!) [962174404620,545603591,618747955225,567206383688,552172851248,557248,554201843752,551131686932,270465,0] 2251425974444190948579915205561505802139121521908094685652484986073739203553674765780419322112603,
row (b14[12]!) [872450073,584535056391,553717800,687465399308,526624,554320406608,558481082388,551106547730,272826416,0] 156866303791785460827142032796473735916000412775609783629048535520578275720154762120869524073047,
row (b14[13]!) [962148220935,621056138,584400897090,528424,552071139353,558616416353,564333134252052,327692,263312,18] 5556197863882706669646861190075851156560086874878497991560794307963973286520,
row (b14[14]!) [756191117319,824778523668,584386154521,525444,558652064786,554320347176,553975842,539377736,67596,160] 35929023867507490742279640854741312204962506289335042560988437402876343569909689796548872881641172728426,
row (b14[15]!) [872556592,558513602567,687501019161,553747468,554470285346,135307284,584392445970,513,539231424,264324] 4036942357174303703745237014609105570356923511120763618498855047086766217174465086624240647502443,
row (b14[16]!) [872556564,687906823,554453501977,558652129298,81932,276959329,551114838050,270664752,552172945480,544] 324503608519965054996727362860230599415068977484707809406482209333879,
row (b14[17]!) [822224993,738496537,283606335522,264336,538312744,558681456647,554320338962,552038633520,67604,557068] 46520024052052653469759688867794721736238393058661412676121680889333471014224673404,
row (b14[18]!) [673480780,541459498,584400961543,551165235248,558618542162,270680100,805405716,589849,540808,264] 286324824326756618848403134766401817244323437073483369104380457978925874167224249731224851657800024804,
row (b14[19]!) [570568786,553914465,618879035412,673480729,824709267463,270496,558631157796,541393040,258,525380] 455129992656109337806775199327304613102155331437018743267424441017868142818889124631322103507996004227789612921573,
row (b14[20]!) [673460321,541459538,604016665,553943047,551165247530,824772206640,570703940,558616444948,192,136] 6553209006390223952763521901812394114705388622417649107737944980325787707210127725271127401586242278,
row (b14[21]!) [809697305,567339454506,673285132,558647885831,564326628925488,142690340,276987924,557376,590096,0] 722557193453833597118121671004964534604093924473303839286471657053450362492564199,
row (b14[22]!) [689644310553,541459538,584400969735,567271362602,163860,272777313,525348,805355532,590088,532738] 1418911854364975644152212374875280025122241397511343465796156269703669375805733664056992655931888477071607566809550588921331593961,
row (b14[23]!) [673521684,541459498,604274695,135216,558631157796,584388321362,824801562649,553747468,538183824,0] 20167555229138106227965326645226899916534243394837595931928918842780574140946481619344242471844432463166741330014954
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq14 : b14 = d14.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified14 : d14.all (quick 10 blocks) = true := by
  decide +kernel

private def d15 : Array Row := #[
row (b15[0]!) [813830241,618879035412,689677832217,270671940,584400961548,309388713991,541229138,260,528,525360] 3577786578197047743426804211532221259969709602371645024215188114260030478172658155661822387030589448120185579,
row (b15[1]!) [570819666,805470284,671359028,551165235242,589954,540932,532487,552188649569,554321510425,295056] 12016034648796495882360255022350837871585699231990386840611626935446141109467611876,
row (b15[2]!) [552307077168,805457962,671359073,567271391239,532672,554352904217,584388321362,604244004,525584,0] 845559374619437666012225479559309515249418681885578238219253412218053962171114749540958149280521,
row (b15[3]!) [558236714,671352929,604028935,805503001,551131678796,584392511570,539295904,545525904,278664,36] 21294309962804454028062895370725740350031493148040172679690096122636928419931128586,
row (b15[4]!) [675577938,570819660,805453831,272826416,552180220948,558631094308,264328,553975850,604143641,513] 1432435030501794889284395629930362732144409132342192095537059228424046484196,
row (b15[5]!) [570819666,551119159338,553791585,552239005721,687270313991,805453860,604250242,532738,528672,68] 38347202350052953426288827180928382197673434509617430846203040057556920611616525477264356315920,
row (b15[6]!) [558236714,270676065,824770072601,687530360839,538214482,514,545538240,604246176,584392523844,72] 96890622521072483072265930856137181888676482077742661967631890359088418241001069478681,
row (b15[7]!) [545558610,554386458649,567206359137,604374058,687270313991,552180269124,192,786592,557328,525332] 11246475722840404304759581586681437568912206788443800846737954938975572556915737217688506739487,
row (b15[8]!) [574890066,805449825,554042410,558631157767,671416345,564358839083028,539037744,604244112,266400,0] 98590458004406176354325969116930329581253296567726830725497709477938708723899817788199,
row (b15[9]!) [570568786,554042410,552243200025,824709267463,687471690772,538198052,545554562,604244112,528576,0] 304437961087864767268613088939654789553020985810839728390215461234097878609552492319643187104735834889,
row (b15[10]!) [608568368,805449810,558631124999,553914410,335677460,270569497,539115592,671359073,557248,525600] 840277440164018494199708136397133188817382799622429295834515425074759446397985571331614192394,
row (b15[11]!) [809697305,570819666,567206359137,687471640583,513,604022804,558647885892,539295904,36,285345864] 171338182431653648162081577902041049187389494600453942422169203467,
row (b15[12]!) [541459538,567206359137,687538749447,604274713,550980620330,557076,545538178,805503012,539234464,0] 53429838623290868236036973526453768190993291263006355325847371266426548279432772741080565690268710865678817793764105,
row (b15[13]!) [554042410,805449810,612663303,584388378649,539238544,538247204,270696468,554336127073,671158320,0] 60419361350449677537153677503452329447041447092772353495234979117970298150506987488435009822722956833680138,
row (b15[14]!) [813858898,541459498,553791585,687530348569,584400838663,513,589872,552205484052,270680132,266370] 864721874915452891073343208231488746953828087694002557985667755450266350151773475170047847179,
row (b15[15]!) [143442,824818343943,671354977,618879035412,541392921,545523904,584400898116,553918500,526624,513] 60997180190552634913788125422722696490442443681559490391141400787442905181489392137109258401086733889344272,
row (b15[16]!) [553791585,541459538,604291079,824770105369,551165247530,584392572948,526596,655432,545523872,36] 868795946503871185431971726174419651866150227755803487701190820828118656952582025986118290222,
row (b15[17]!) [587276295,671359058,805449825,618879035412,554352967705,532624,551114901572,266400,526656,264228] 12375280996957691453365595810018334333852747661869448863033389449361887556834065,
row (b15[18]!) [688132193,551131689042,539037721,554336190506,584519327764,805355527,558681425956,264352,590088,0] 872870019792125281531416111751465661186962117519856773703098425316537226756027535049611373285,
row (b15[19]!) [822227041,604374058,584251936793,551106543698,558547124231,554321461320,671416356,526596,294932,0] 1482150204453655883119482402376831005397654678164379776719383857065272038,
row (b15[20]!) [704921607,567206359137,545653842,541261849,824784785450,618752247844,327700,272703536,526624,513] 875925573999460636663047794250329280487504182124590069526609250832555483085085471624654779113,
row (b15[21]!) [839004242,618879035412,554327752801,567271360548,687465369625,558618574896,285286407,514,513,160] 1485601077216076760193968863345358934325217614957208064887509573689187050,
row (b15[22]!) [738476074,553791585,558749534244,309388713991,552176091161,805439508,528432,270404,525570,557376] 7356340226618669242310379399310514293640572661831612941759032996732549556403004188480601393029198604,
row (b15[23]!) [872558640,570691666,283604255764,552104661017,567339454506,554321477704,671367175,545554576,513,0] 1483875640834665478921159911969263171876467070753495646316821763168678669
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq15 : b15 = d15.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified15 : d15.all (quick 10 blocks) = true := by
  decide +kernel

private def d16 : Array Row := #[
row (b16[0]!) [549848146,824843485191,567206350945,671383577,538198058,584392509508,604127268,539234464,327700,0] 195717496198688466761819532133284374790842148802216434268759753430448689724030453424125840893301097759047641866,
row (b16[1]!) [549748818,604374058,805486599,584251936793,671354977,567206412324,525584,539238532,327816,73748] 12535392672834989811420683424503041723612377417729060945310130720420303606940467,
row (b16[2]!) [403785764,587399175,562911395937,824770105369,551165235242,640,604246176,552205426708,278600,264] 101477547947838602833952375606955836766502431764541061889840407598915817702437655,
row (b16[3]!) [688132193,549848146,343733735449,618760638506,539262996,805355527,551106543684,570689728,72,136] 12577917191112916478671459339414677870527082818857920744120748801343033287711462,
row (b16[4]!) [549848146,704970759,285352033,302186516,618748053529,824784785450,553912392,538189956,526372,48] 12592401803349969467717338067097841590609541108697451581446275778926436309015274,
row (b16[5]!) [738234393,549848112,786474,567237746695,557200,552188649569,538189956,272793682,335677460,264260] 851617577135949958513997386992463997618254993127171022841699178454545315186663432925966,
row (b16[6]!) [675561514,558749534244,567237877767,824801562649,552176074849,584451229708,604243988,525360,264,0] 32675084170128153192975769625214557694589361912147813206350759914749076497871540800940812,
row (b16[7]!) [675618864,567339454506,805470215,584388378649,552188609548,294994,618745970724,545392660,513,136] 824948482190824713093991338185612736259341125192480210074381,
row (b16[8]!) [675577938,567339454506,824776376327,260,278540,627335921684,538189954,552238878745,147553,557248] 58054039576626787797692625464143644560383987715109378961583078864597773070,
row (b16[9]!) [675577881,833425031175,567339454506,266322,604258340,584451229716,277176484876,539131976,513,136] 322829484858793008750040149278442538994398202107023608263439,
row (b16[10]!) [541459538,805486599,687471690772,552205357081,538185770,553852964,532610,604243980,570753156,272] 392262418822147051630507427349232336230374536158428677502553101258045922474393896967812674457398434901428724489,
row (b16[11]!) [318971911,541459498,687465369625,570560594,558681456660,553918594,824784815116,514,590084,525348] 19288756285797823242818914664249918823767686896859879123103177504634767802887839397126066350717446887506457410,
row (b16[12]!) [541459538,587407367,805376025,687471690772,551102332970,604244128,539263108,532800,285345828,12] 274110731732521423906164870253869795980617658719891961956661480559189520847823359953421717222214,
row (b16[13]!) [687935530,541459538,824843485191,618777415705,539234401,551106543636,558631094308,570689548,320,0] 2299073918982861845084350978187048332464599739041301842562224949068946275334786094863278275942767094501,
row (b16[14]!) [822288391,584519337996,671125529,554327752801,551165235242,264352,558482133040,604274708,526596,0] 4085311276180757199868224968286917015229004164595818725161194159384480657174177736604390,
row (b16[15]!) [541459538,627367362567,552176091161,805441578,525380,687471690772,601631098892,285409316,136,258] 101622288078365052588786855160347246531826218587698294608254217789228365948422923,
row (b16[16]!) [570819666,688136199,309374029849,272,824835090452,612634672,552239005708,551100227620,135265,516] 106846890709191326652310602966370053537789659817076151412413760813304980234860947669734,
row (b16[17]!) [679561252,802823,403771434,618777415705,554327752801,564326691815436,570691714,163860,526656,72] 516519602437282025439776116136348721518524492477652453755103784201175198226359015,
row (b16[18]!) [679743585,838996050,618879035412,552188674060,564326641508388,283669217287,554386458649,540740,0,0] 516505110755931279630128204478680499791585479225011078997801609842694046383084267,
row (b16[19]!) [872550442,679576596,403785764,567237869580,551114901572,584266620935,528544,539234329,270384,258] 1598816659079113631226276135027045667494430457591010281044408902645358143484169049041679,
row (b16[20]!) [281167969,687532445721,570819652,824835096583,513,553943176,541343904,604022804,545394768,526408] 892752629280255833379766858634184079544207789267947137678004114196358876263264895566628572393517056330274168513864700828482,
row (b16[21]!) [549603425,552176091161,618879035412,584400961543,538249264,687471673380,805445700,540960,135240,0] 19680823193538024169154164502061765989573706397121608483267179018201217752220368177557885983555,
row (b16[22]!) [567237877767,554327754849,618748084249,545653796,570755092,81932,539103280,805376042,640,525584] 3850287225025268059632422948942335898194702096946521241232479860891120500589418867914746947657386679285284755275990152847074302751,
row (b16[23]!) [612663303,687532445721,554454564906,824786912268,525360,526468,584392572948,553914504,163908,272] 52253832500527347515927261038387232966027211961388628774035832555344483074751088354059743533343586590864668054559524
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq16 : b16 = d16.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified16 : d16.all (quick 10 blocks) = true := by
  decide +kernel

private def d17 : Array Row := #[
row (b17[0]!) [813844577,554388586521,567339454506,687480053767,538185776,552205426708,589860,544,135248,196620] 459005014365867275370326567750866449147667440106235453094006294579052576480726313786670276293404472342543695176894506900293,
row (b17[1]!) [606351408,805455969,567339454506,558513602567,554321510425,538214532,671162404,584451235860,272,0] 7783537684728758073577729626286088087612943191876028483923509723544293323749080808075793733867565918,
row (b17[2]!) [570819668,606113817,554327754849,805445639,551114965004,671416362,553943172,532740,73776,264352] 552530669518858559452890989260686043707493862468726176409928658287690341567058755253158035403888131050946544431942,
row (b17[3]!) [394282,557981793,620895567897,824835096583,551106529316,558647873616,570703944,671416332,68,258] 7928784819467669833942452788540219224770414111011715341718199332116200827317860631327886343206359831,
row (b17[4]!) [554042410,606113817,824786912268,671383559,545538244,570691720,564326658285588,541392944,270416,0] 3024171379927708379515606593305287781822775164965904237908740453558677965767697863187712167681006749245854661554969,
row (b17[5]!) [553979946,621026525196,545409121,584400904199,805343257,687465373716,554327769168,192,295044,513] 8048400108757011835233523350386609796172702311414441778471776187175884069329738539495828423465583386,
row (b17[6]!) [809650273,567339454506,687480053767,620924899353,551100227664,532528,570621964,276987924,327716,0] 612183607611657790908726673982545113606107470903191776873083115550385748782587540697951,
row (b17[7]!) [606113817,824786912268,554454564906,584400969735,671354928,538183700,545587332,540936,163908,288] 213399448402293912003500891179315521111869724994606325788996882521987662663073570490482775153514997734724228074712309078882913063,
row (b17[8]!) [687538749447,620924899353,558618527841,554454564906,270671908,538198208,768,540740,557076,163852] 4801371438233469447705013046709040469343869309973697768695328406630650581629352267401515255524727103164088231183054332712,
row (b17[9]!) [813844577,620924899353,554454564906,570621959,538183716,272703536,671367180,553812036,327700,136] 3036196211734383931653200103429263619591124969154455819814486507216545357419070393593559086208643882927010850304864,
row (b17[10]!) [620895567897,824786912268,554454564906,570695687,551148462148,671416340,545456164,528,132,264264] 572969304578106418563302678794790132598968888796314829726738110676588693932114153415769600279749259601762049872672,
row (b17[11]!) [541459498,671432711,824786912268,606113817,525384,528,584392572948,558616416304,302129220,266400] 4821545267810931169165802509161623773654254805457584556897953071748142018842012657793369472143223842866269723027863032568,
row (b17[12]!) [822280234,621026525196,554327754849,687465369625,545394768,570691656,327716,302129159,538083348,0] 362086137129287900510767404150438906555958956640074343501768844699878204147851691006477626903852441565952761,
row (b17[13]!) [604374058,671363169,558631124999,570492953,513,805445716,554352920648,526656,567206412324,135216] 12104870810362992051520539101229927620260732938308208416271661654637547634388992764551187575896337088399014769,
row (b17[14]!) [671363169,558236714,558647934983,618745958425,550972231728,570753170,786498,526416,285376584,36] 15578234485968342037507425939405791341396066573895924966430342891885512896350134784178181467024,
row (b17[15]!) [281167969,618745991193,554454564906,567271366663,525380,532672,557328,655426,805380144,539262996] 484483675498933923505873192654981384689088280640929590077234218469522729781057614897112193193219876237973641834527601,
row (b17[16]!) [574687257,281167969,567339454506,824776409095,539295904,525570,604258436,687496830996,545456176,0] 984907011740219019642582506330761133376813321153787795265056416253067658360013783536765145988,
row (b17[17]!) [554042410,281167969,805507097,558647820295,513,618745962532,557376,528656,552071143444,671156272] 10931033417119794687785935832227966077957030317153771538375195478422764467635380392723501861272731184621761346,
row (b17[18]!) [608469138,553922657,292225622023,584451231769,558749532196,671131668,539107376,786624,525378,258] 14068740516009279836261773009295041159163102750982504852514597598423932295267166,
row (b17[19]!) [675610649,281167969,618879035412,824835096583,525600,557122,553721892,558616445008,539246660,136] 993055156723044866059192254277383272990585740134087010233586847883764508648254697306573185862,
row (b17[20]!) [704724999,281167969,824835090452,541204528,618777415705,567339458596,278594,526656,545523780,513] 8338908981746737909483234339390767374867051499916209084472796478881198700497183182804804575294419716,
row (b17[21]!) [738471984,541214817,403771434,824801574919,584451231769,551100227604,540708,539263048,520,278594] 221626085218384650992673350319560219355272949712547047085526048810492469102801767,
row (b17[22]!) [549603425,618879035412,552239009817,805388295,525360,671383618,570704008,553914440,270528,264260] 70241587859959009607861596140139952800017610414301535135495097944929233851230773015321508686564064137405328,
row (b17[23]!) [549603425,618879035412,687501019161,824835096583,538054728,540992,539246660,584386224208,270496,0] 1003240337716585473376803853209750693382064796337982906640795578812025691819786382389624904593
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq17 : b17 = d17.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified17 : d17.all (quick 10 blocks) = true := by
  decide +kernel

private def d18 : Array Row := #[
row (b18[0]!) [549603425,618879035412,552239005721,824709267463,525572,570704008,687471659044,553943236,264272,0] 8475597567885617683450895795862619980219396118462573244933201548588381399482935864722107012588057414,
row (b18[1]!) [549603425,618879035412,552243200025,687471640583,538183752,786512,570704004,553943232,142673956,0] 14445064850891910165344217381560230970001774827323946088619392501886163288671047,
row (b18[2]!) [549781650,618879035412,687513608199,805373977,552180256865,584388321360,553912388,525472,196644,0] 121538354486011564068876134407074988266002855506124826263505053438860688518737347783538,
row (b18[3]!) [549603425,601631105031,403783722,824835084313,278594,539234376,671383572,551100252228,604250244,0] 1021574648967360620840571310230634532483997264963665708520051156578004791089971936249023761286,
row (b18[4]!) [549603425,618879035412,671432711,552176091161,538214536,805376048,570695812,553721892,264384,66] 1734065644477908816493277165094282782886543732290332119088706609014379331,
row (b18[5]!) [621151274,549603425,824801566727,552205357081,538185776,687471659044,557328,139284,327812,264384] 122388272169782366085766044790364649699177413958592597694776270001681877761818610674526,
row (b18[6]!) [549603425,822153258,552176123929,309380319252,687471673351,551165235248,604374052,557314,163912,0] 14618753007177715533496607779432046782413532004650264229570228792558442152264519,
row (b18[7]!) [549781650,721839792135,403783722,539234401,824702963737,270671920,604250244,551131742228,540740,0] 72460230519789286662403829092400666737927448097401378245763457038817765674504649700683888234397178272205572,
row (b18[8]!) [859131938841,549603425,567339454506,36,687467470896,283635695623,538247188,604258440,264384,514] 122873822023089243447819730365775357886685567043621464422707525051171617411548839975687,
row (b18[9]!) [738463786,549603425,824772200473,553943176,570753031,552307073044,551100170276,276987972,272,48] 1030740326656355784384440548255757509375249305100740901317518432490910197780777233298541802344,
row (b18[10]!) [893495853063,549603425,570819664,528,687480047652,552205422617,538189892,73748,272826410,264352] 207950663024958779319739789393717863680009698218025174373855435627,
row (b18[11]!) [553984007,554454564906,824805754905,545358868,525324,539246784,576,570691730,671352880,302129220] 935357268009702123298368731039288540137753608960121385712265893299049802428298985407490446890062848960,
row (b18[12]!) [612646919,824786912268,584388378649,567339454506,525476,671352852,539263056,541335618,136,327728] 45370424908580200930325074129738845275147976028403164163897542275966290664017975782155202,
row (b18[13]!) [813794324,567339454506,552239009817,554352920648,49164,604119047,538185920,655632,570689616,66] 278390503311004017128490260097898236655061488753521131310253932176693372242629629208899908287227,
row (b18[14]!) [872583193,554327754849,567339454506,551100227664,671162375,584400832524,552176123952,545554452,0,0] 44846376243320198215815414100369485582393853948755200543454895559507,
row (b18[15]!) [675350553,604278930,567339454506,805380103,552239005716,264384,545538145,570695760,537968652,136] 1039906989763911748048830111741247679893689142353582273153097610012177416574404788456995019592,
row (b18[16]!) [627350601735,824786912268,567339454506,671387673,552238981140,584386220112,541335744,525360,66,0] 1763398068719909951452229610169696472155772150605967293245520253410091977,
row (b18[17]!) [306251801,805455969,618879035412,696120295431,570689728,552188645448,541335632,553812036,525324,0] 1043981062203965992380395908519370047010444012894595194750245826314628593408180575828579472115,
row (b18[18]!) [813844548,552209678361,554454564906,567271391239,285312012,618745958448,584258226196,655432,513,0] 8774706637692452860569747439559119854271903845563810094652341660119861538469023336634774349716404986,
row (b18[19]!) [604278809,567339454506,584468013063,554327754849,545394736,67604,805502988,526408,655618,525472] 66119200006486915358364389705941855422826725273307607681009904460004171774448850547401191786536173749210948398,
row (b18[20]!) [620892202,545558674,541392921,687480079372,270606356,824835096583,539362372,551106543682,557192,0] 14850351185858299558257247919180492295273835995817456468072787250017878711227188,
row (b18[21]!) [822222945,551135889480,618879035412,558681341959,270402,584386281484,552071139353,528464,640,132] 8783250586854655338984123954093032397110968325322585695575072177313780359514504356013026357071074109,
row (b18[22]!) [738496537,545409121,554454564906,824776376327,270667848,552180285460,537987084,68,540992,557328] 14879285239043130215707562818879255649481445139680987916357579153045611765322580,
row (b18[23]!) [893495853063,545558674,554454564906,671187980,570560537,160,539238592,553912388,538198082,73748] 973229056064461277237336732922966882906739546001878807245582439365275046741
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq18 : b18 = d18.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified18 : d18.all (quick 10 blocks) = true := by
  decide +kernel

private def d19 : Array Row := #[
row (b19[0]!) [671420458,574816281,805455969,567237812231,618879041548,552188645448,558616444948,80,538189890,0] 1782376206125998424216987543471339040479245143430363245336251721866077005,
row (b19[1]!) [612762644,272779361,574947353,824801574919,551114903594,687465369648,567237740556,539238592,136,0] 1785851493444724286265685052484340619069620591541786938413240857657353165,
row (b19[2]!) [574947474,696086773767,618879035412,539037721,285312012,276987970,553914560,525384,768,270667824] 8868619229361308654369851569029442112070686805150051177561681118174040432713187982873088945956262643,
row (b19[3]!) [272779361,575013960,687465369625,604119047,551165143060,813830224,69255180,540832,539263168,272] 126273493033263266794185025992895469827213226854196832827733704350215836556353169537788,
row (b19[4]!) [621151274,824786912268,671358983,588681248793,538058820,552205422664,558681456660,272697392,272,0] 126153794031999516707931504046094768233716122837112412057428369482154104521708510663477,
row (b19[5]!) [575013960,822222855,618777415705,687530354708,558618527841,552180285508,550898810892,264384,80,0] 126394909809987850901803662434314248543662028213209540120835044587185517404702646489918,
row (b19[6]!) [561177,738492423,276973665,285282346,167839764,545587248,552176066640,554042380,805441608,525570] 126394909853614674721509468125130127368078144029720198030344032552816722700784973665110,
row (b19[7]!) [872554503,588681248793,558618527841,567339454506,687496830996,12,270468,551114932290,526416,48] 25452413031005820190790746880589697462383735336152011395927,
row (b19[8]!) [570757145,612517924,567206350945,687496839175,824835090452,413459857420,538198176,528648,526472,0] 15125343456256666296321248479548898328718894865386849180876884865480855772021556,
row (b19[9]!) [570757145,567206315020,618879035412,696086773767,551106515010,541261872,824786886692,539246752,0,0] 1808259442182986891781578920943129709119663570624493860633982470876906325,
row (b19[10]!) [813844577,552243200025,618879035412,584400900168,567237812231,687465381924,541132848,538116108,0,0] 127609078055805206171064269196309448413946005753060346377582693508133097642118604735316,
row (b19[11]!) [704974873,618879035412,786439,552188609548,551106529316,553783362,558616477744,528456,80,295048] 133681968836191842198402561399672015094913532328253621944635937535955280288887546,
row (b19[12]!) [671420441,859136147463,545409121,618879035412,525348,528648,540804,552104673292,285376578,264264] 15226661542966520235684665221018724339241417284470028372028923208494204877619955,
row (b19[13]!) [608568362,679755873,584392458247,824835084313,551131695116,553914434,552238977072,277193236500,0,0] 128094745336948352427466080763206389803331470677555314781951236707200981433346351510369,
row (b19[14]!) [608568362,813844516,327700,526596,671367265,567237746695,584386220057,201375756,538058832,163906] 1823786689349999475914892871564110931942985857582794395954831621410075490,
row (b19[15]!) [608568362,601631105031,558618527841,285409316,687496824857,552180285460,805388300,264264,132,513] 15284762362397606539608870275841676156562519106468037817965443625244406460793711,
row (b19[16]!) [608568362,822218849,687530348569,584392572948,558513602567,539234440,551131695176,49164,66,258] 217618003549827073574177874732088776246185785506067274335731123019,
row (b19[17]!) [608452650,721825112084,558618527841,824835084313,567237812231,538247216,552307081228,276959298,0,0] 128458995797662711841278243238301813494896573254336113022494707721094965048035315704570,
row (b19[18]!) [608568362,839010376,277168096276,687530348569,552176123952,545341447,285280268,553918596,525472,0] 217003750844890941128965513034072794721122662308714472637173447420,
row (b19[19]!) [612762644,587530247,824786912268,551102267434,552205422617,671367234,541329568,277020708,139332,0] 1122621519155158726789437732149295509106673141182355459554670430184995055180716776115020,
row (b19[20]!) [612517924,822218849,541229081,687496839175,403744788,551102382128,539238468,570753036,264328,66] 15327993733393329715505903524887755155498651883292374686033690127185438592009033,
row (b19[21]!) [612417543,721827203097,824786912268,554336190506,551165239332,264212,276959312,554042436,526624,0] 9048050505466904104478830815105733941726688814382768556629459819397429541960529505858774099687811834,
row (b19[22]!) [612646919,838930457,153191436,554454564906,567206412324,266376,671416340,539103280,525472,270402] 133638560868508824590111294909885849052711585678641955712324608626020169875743484,
row (b19[23]!) [679743585,587530247,554454564906,824772200473,551106529348,526372,576,270729228,302063636,278688] 75972220645662793999535936917919099066207507188641887876348650026511560588336247408912360157011311025394412
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq19 : b19 = d19.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified19 : d19.all (quick 10 blocks) = true := by
  decide +kernel

private def d20 : Array Row := #[
row (b20[0]!) [621151274,541343841,584388249625,696120295431,538116108,539263108,805455908,276987972,20,264264] 9065138399717235044434907637521462309399234267373448841576890183820851571413018437974952981067086618,
row (b20[1]!) [859131938841,679804948,567339454506,554327754849,272793672,196620,604258311,539050020,525360,258] 9065130054985432575460842575033445050940228418364544127233734996633162310799441987098149441623036680,
row (b20[2]!) [872452121,696057399344,567339454506,270528,302139404,584400838663,554321477712,539067412,132,513] 15342453614949464197090012251217868433729011853909863690395856022628009316193132,
row (b20[3]!) [620892202,833425031175,687496826905,570819656,12,552176066657,335693860,541343810,525332,264352] 1081667224232161158789510193747686334264395659034670836480544474364647748948939990670556410719,
row (b20[4]!) [813844577,704970759,604022804,526404,553715748,554321510425,551102324816,285347912,403750924,288] 76115494349128829682149106958675653544785676034982164922628473389348114067842094921844345067746602365629189,
row (b20[5]!) [756184813593,813844577,567339454506,343740039175,167854092,541343810,570499092,539263108,525572,0] 9424347070785111033976841343177984800733373014999843569069132623057080520602466210376088433513,
row (b20[6]!) [893495853063,704712729,403783722,554327754849,551131742228,539246604,567206350920,520,266306,36] 133204326400909594503348426413564773513287155085195040912160005531700706421011200,
row (b20[7]!) [839010372,756184813593,554454564906,567212642401,558681341959,551102349384,20,278540,526472,66] 1117520294900749590291768502520447543798465983922937031222888186893638311763634582231809,
row (b20[8]!) [403787818,562911395937,824801560601,687530360839,564341659213860,556040384,557192,604250244,260,0] 2446093423562390618987351876160765247844531759492451852936031996078260595855184716,
row (b20[9]!) [549718113,569486942244,687496824857,604143623,551165251626,270528,805439568,584400904260,266288,0] 15429297728631487846835094457386556817820871737773419117351175581157292310586189,
row (b20[10]!) [569486942244,584386285593,562926061665,618617946119,538247210,671383618,805470288,266384,270356,0] 1844491930854662738465320347484243608572754498716948051213925213425529611,
row (b20[11]!) [549848144,704970759,569360126049,285409316,151064618,604243993,309374033940,279315548208,768,513] 9142040203041670538700395717430787749212154828785158243118593690163550301298081993647626696736119558,
row (b20[12]!) [563044485168,738492441,569355935841,584451244039,285282346,786592,283604238372,551100223560,20,0] 875901059755115035098479628641180107041588014831551973100634252648314926872132499567469,
row (b20[13]!) [545653844,588746197017,569360126049,805502983,537993264,671354922,604274832,285352002,270696460,0] 24747659122508636771560758704803249703766553945401158743207086250046647981467315371043718,
row (b20[14]!) [403787818,569355935841,675547161,584392572935,327810,558647885890,590096,805470280,537968652,36] 15559563844383478578491786522891647310983885184357626868268379530864121961696150,
row (b20[15]!) [704970777,403787818,569360126049,558616477732,805380103,604246146,554352918594,513,49164,278664] 130656592813891384695605438961062050570889208235688293815755824025413182771628102388670,
row (b20[16]!) [604374058,569355935841,588681248793,824801566727,551106531394,558631094340,671383632,327692,48,0] 1101018076217538781034606173264855877928847001109163757607818347136615465862275597799182631703,
row (b20[17]!) [403783722,555884641,687530348569,584400961543,551131697224,623047215152,824801560588,532738,260,0] 15689829958578954053375030265125804961769210383969257665130480582136116498680597,
row (b20[18]!) [403771434,555884641,829096527897,687530360839,302141512,545341476,570704064,590088,538052620,258] 1875549793124033525732482839006631043046533311995606099240831551855985432,
row (b20[19]!) [604131370,721839792135,569355935841,541392921,283604226096,558749517860,302071820,768,264384,513] 77981201941501554950856640240691921698922498714055067655840193587136553537093527440029215511135830684009245,
row (b20[20]!) [551165251626,569355935841,859129843737,687480053767,545653826,270696528,277020708,589836,516,48] 132226711384680048702609870407009560454526578418382914580327676377884138998973482468126,
row (b20[21]!) [872566826,556015713,570819652,687496830983,554321477657,558631157796,550965919756,266376,66,80] 223795074053907092277503110364375062668689446562207891747168650012,
row (b20[22]!) [556139588,285352033,588681248793,627367362567,551106543636,335679530,687467464752,824770117644,0,0] 3860690751682920599758572547210123980247137767830168336633663214792315916548548016997423,
row (b20[23]!) [556139588,679755873,604114969,272777258,588687476816,538183700,824709267463,196620,327840,294978] 9329992484142825296201450808303278603912689477267524579251780804173521174110878076141246337819808507
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq20 : b20 = d20.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified20 : d20.all (quick 10 blocks) = true := by
  decide +kernel

private def d21 : Array Row := #[
row (b21[0]!) [556139532,805519367,687471690772,574947353,564326633115696,618760638506,558618542146,72,295042,0] 15820106675582254158204317181401224098606506153996684895086060635494739177841461,
row (b21[1]!) [738461721,403771434,569360126049,574947472,302129232,292225622023,805373972,558618511408,12,513] 878572111257559490012748409115300027929626140036568426357802704938125530859464613188451,
row (b21[2]!) [570626073,809640033,569486942244,618752278535,551165247530,687264022540,558647871568,20,272,258] 48134507985219964274232689699673846938412659569510949599654734,
row (b21[3]!) [556015713,696086773767,285413418,618748084249,584386158612,67596,528769,525348,335677488,786576] 133072834966506543423945213982851875665366311667726341184767106520998218446534934082390,
row (b21[4]!) [570626073,618879035412,569355935841,813842439,538183840,554386458672,687480053796,294978,80,12] 26899508296165584584564829140035120415269646280028531536727,
row (b21[5]!) [555844620,618879035412,721827203097,558681440263,538189860,805507120,541343816,270671952,295042,0] 184636715289274053164751557736829969349573832376894699659845303026259614473644518295364339,
row (b21[6]!) [839061529,554454564906,569355935841,618752262151,564341690664972,671162416,545587330,258,20,36] 225229216286793606782090893194649594293370949464996908146454774524,
row (b21[7]!) [554454564906,569355935841,893489549337,558647885831,513,570704068,671358996,270606384,160,67596] 312786762245624764638231759355910608509082172980672984315633875366718,
row (b21[8]!) [608568362,556011617,696086773767,201363481,551114901516,570753168,270696468,824772206640,270402,0] 1120369920425467217822000484835747645598696083954884207487325126522157324020189183830264984419,
row (b21[9]!) [556139532,558647951367,687471690772,623040954393,551114903594,584388321346,805439524,327728,72,0] 133801424787311782700636190006058133528411278744787223905731807919866536345174697718565,
row (b21[10]!) [608568362,704970759,569360126049,558647871568,786480,551114965028,270606356,272697369,147468,136] 7378145186070142851330888872540830198138895653729176496549819503463987116342174262260996137723,
row (b21[11]!) [675610666,556139588,833425031175,604246152,285312012,294932,277176459300,570492953,538083408,130] 134044258326812443960861710575760405018680497976650166505162606849505176669866782913392,
row (b21[12]!) [618879035412,569355935841,824801566727,691791792153,525324,557376,558616494116,270404,272,133168] 97608548588235192640949338003818939775757273202504012293935792831018963328800483291837258,
row (b21[13]!) [675547233,618879041548,584468013063,272777258,555819044,824801562649,558647934996,538189890,130,0] 227491032119750923634742130055307620128022386886075258348708827979,
row (b21[14]!) [675610649,555844620,839057415,618879035412,558631125060,551102318664,142688292,276891696,264336,0] 32401094373863782534019007084661388795657838861923095082502416554957990334193168955756968723208,
row (b21[15]!) [675553377,872458260,556139588,570621977,292225622023,309374042124,279315548208,545523748,144,513] 171408335931076043273693254546485083522259463536974041428585269580468886382,
row (b21[16]!) [541278250,679743585,569486942244,309376124953,335593479,584400898060,604244128,786500,525332,264] 8110890554974425778767514808870665475576549245639279698529627299468187811746588344797824791421590319944,
row (b21[17]!) [679821319,556011617,541459498,570495001,564333100730388,824784789540,618777413644,270667824,192,0] 180662014824791994818205243267210607996148269854768902700738672715943086225482080871256905,
row (b21[18]!) [859131938841,696120295431,556139588,201369620,277193244684,541198433,618752262180,538185800,272,0] 78851727884066912312444020039332915165743626039211314703884665700266210851916080855351966755826400854803208,
row (b21[19]!) [872579097,696086773767,556011617,554336190506,584519327764,551100235812,283604226096,67596,132,0] 1112233704625136934040415005007716763611383676900727816446531768006050704932321177392359150446,
row (b21[20]!) [394288,704970759,618745958425,569355935841,538132522,545392708,786468,541360200,276891668,278540] 57615792468955123207123886196708670878125717913755015414880208327015455081722383781576576046668466102217263856,
row (b21[21]!) [839073799,604374028,569355935841,554386458649,525360,532612,655396,285282346,264264,283635681300] 966901533697069679036562945243952332232761368312818761981802573163916602739970877933389753881337,
row (b21[22]!) [893489549337,554454564906,721839792135,569360126049,551131742228,558616350768,66,266376,147468,0] 1089882479342365334673709603089734536246370965942331926780297957231966704707142557386590702337,
row (b21[23]!) [551114965034,673480788,558681341959,567206315020,584519327762,829096527897,270468,136,589968,36] 8646306986923002199791663608381582827217740000321846227690509134616
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq21 : b21 = d21.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified21 : d21.all (quick 10 blocks) = true := by
  decide +kernel

private def d22 : Array Row := #[
row (b22[0]!) [570819668,689627563020,833425031175,618745958425,537956370,553787458,554386473002,163912,288,260] 88683448340129251141070115830871743295279456858441696619699496029067,
row (b22[1]!) [673480788,822280234,554218620953,558616428641,618752163847,584519272460,551165239332,266312,132,0] 54858603513232737118951840277077089310794158820856884105407346571834497988,
row (b22[2]!) [673468513,608568362,283669217287,545407012,824801574924,584386220057,553943112,538058770,66,320] 1910460399848981605445561103413118538070518454828337744659696184549491446,
row (b22[3]!) [673468513,621151274,786468,541335744,558647885831,584451231769,538058820,270581772,167845906,66] 16046888577544210944096497752948610424902320424959257735757644399108552982399786,
row (b22[4]!) [673285132,604262442,859131938841,558749519920,528528,567212703751,564326633127972,167845906,320,0] 1128521793764996700435835073857676033401953508906203029429751546240452995231037586808894786395,
row (b22[5]!) [673468513,872562695,584519327762,196620,550968049706,545423428,554352838681,553918500,136,264240] 100850051286510099801426269250480164246542761298446076378259615918628146010,
row (b22[6]!) [558236738,673464417,833391509511,604244004,570495001,538116108,335679530,302063634,272769072,144] 1989009800508131956527346556490550748355856181839207907214622415280388253238136850125416284144382,
row (b22[7]!) [558236714,689627563020,839057433,589831,545587236,551100223568,272703536,276971588,163906,139282] 271869945438913340762671539732033302488805858040956511462295729379381890914517619106844723747888366437,
row (b22[8]!) [558112865,872562730,673222681,558631157767,584519323666,551102324816,270696460,73776,294978,132] 1437906286087548352302394480388865893199057321324437872958197417831286537218753380,
row (b22[9]!) [809713706,689619174420,558749519920,553943047,618745958425,564393230223372,557192,73764,278594,0] 8648775244052420650921103011974488019464676184146176591668386607965,
row (b22[10]!) [809697322,673255449,558698233863,276923410,567339452452,564326628925488,604127244,570564628,288,0] 6542733240752330645840211219491655891785012321332735733527394653020,
row (b22[11]!) [809648170,635957288967,689619174420,584451231769,558749517860,551100252232,69680,201345036,272,0] 1496788746906167827223764910023187601283674008625790516462781674692202781395391334,
row (b22[12]!) [571634425890,272762905,721831411719,560778580065,564326691815436,309380321298,67624,872562724,0,0] 81688560628569594253509481048838984128819785377314605352554830706604150334092192519631043865421180482844193838,
row (b22[13]!) [704645268492,893491644441,560897003568,588695871554,279374241810,283635695623,73748,525442,288,0] 139816597199258009350291224365092685612865715954704549436224659448781061938491735622466854829945301934702466116,
row (b22[14]!) [917556,269617228,557316,604258346,551106515026,539263105,541393040,567206355041,545423367,196633] 0,
row (b22[15]!) [539394124,551165251626,671358983,541343874,136,584386281497,558618510418,786529,604242992,540708] 79750387975461917641634739436737534182363857803653800150261937458606827790787085062,
row (b22[16]!) [838993996,567208452193,551165251626,618760667143,558616413232,687471675428,541458457,526593,192,0] 5629415115488787429304079502273130833522142495994020621,
row (b22[17]!) [917601,604131370,552172945484,554352904217,558631157767,553975937,264328,570695762,538185776,36] 3072396792581354057806861162,
row (b22[18]!) [688160844,570822681,805390372,558631157767,554327738465,551100227632,335708180,604242986,526465,0] 4306446109929356613494452044951590950685397707908442852,
row (b22[19]!) [541491282,567206359137,618764829738,584392572935,687464325156,545329200,805439513,514,538247312,0] 134964072618336244098720507770688335920804588682121329615507449979883955490089436001070,
row (b22[20]!) [704970777,805449825,604262442,545554514,276956196,567338409991,263298,551100284976,516,539115588] 228795814077284927309529817115203899873175006303744311485423760211,
row (b22[21]!) [839004242,551119159338,552306020377,567271391239,554321461345,618752246832,671351880,545392676,0,0] 1920768357083461142561483825013171088447680205773478048905781491200406267,
row (b22[22]!) [962148220935,282721,570568786,554320461866,270664740,552180285508,618777413657,538247312,528,520] 26578419309818430554842811063008412328764,
row (b22[23]!) [538251440,584385179730,532487,554336125994,552205484052,618745860121,554041441,805439560,655624,0] 1134978016358109375647906892620797958907828019904399843908296511848578978695288402079905743662
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq22 : b22 = d22.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified22 : d22.all (quick 10 blocks) = true := by
  decide +kernel

private def d23 : Array Row := #[
row (b23[0]!) [551169441834,587465868,805470215,554327737426,687465399316,393252,539164697,604258434,532768,72] 16143259425206699260389059177061876678847052913889430379888648548945904864854831,
row (b23[1]!) [604389418,570757145,805449810,538189860,532610,554352903240,553912417,671137799,552172945428,192] 66279499172085993302615827310021973064585129655463472251495956223078784903024097750749961,
row (b23[2]!) [688197674,805449825,554352904217,558615396434,570695687,538312776,604244097,552188706852,48,20] 1927877360903303466606401470948118323753521419178459267432050706294856458,
row (b23[3]!) [962148220935,584385179730,553979946,554321477657,604127268,283604255764,288,538198208,520,526465] 83761599012002641790415182304021993483604575082,
row (b23[4]!) [809680968,584385179730,671416327,567071019050,552306050068,618745860121,525584,545554624,264,130] 440256913220518652763391620833758748589077797869482855,
row (b23[5]!) [809633889,584385179730,671399943,567071019050,551100252180,618877980697,270528,532800,526480,72] 230289107450386534896487753312160297444806441190184293539204467468,
row (b23[6]!) [809664537,604389383,539111521,687464321066,558616477744,570557522,525442,553943112,327716,270356] 3276687061159640441574554916016919468837127473402635,
row (b23[7]!) [809648170,570884121,618745966640,687480053767,553781345,526496,538189906,558647870484,263204,68] 429221360348721528101295754629738439905600869163506625938285,
row (b23[8]!) [852108,552306050068,671383634,567205236778,584388378649,184623111,541343874,538189860,545523841,0] 50377962448983163853482241701217780611653487401919315,
row (b23[9]!) [570568786,554106887,671351850,564326641508388,541229081,545570945,824770135060,539238468,590084,0] 70654147278855056716063162350321444991671231033399083590783543342018529803122082657,
row (b23[10]!) [738508807,805449825,554327737426,532737,584388315161,539295764,564326641508388,567338405930,160,0] 107637801011629614846356981710153393669234750025473954259568059016231,
row (b23[11]!) [570568786,671399943,872579097,551232251924,554327738465,558615429156,539234433,144,540740,264264] 5300385906007690912188889552630653073853636206282146645,
row (b23[12]!) [939597831,604291212,554327737426,545587360,540769,552172929060,584386154521,551102382122,20,130] 26578370713508353929441131025732592503898,
row (b23[13]!) [545669127,704913490,805449825,554321510425,538247298,618748052522,553943108,552172855332,20,48] 16243944949577531520546764322304665522497868393292310013618103522265055942742757,
row (b23[14]!) [839004242,541474913,671162404,567212703751,618748052522,551100158000,552239005721,545522818,20,0] 27535930276701764648815461506602006670312119651714433254118,
row (b23[15]!) [538329130,738492423,553791585,552176091161,584250892308,805439536,541328466,545587236,270404,258] 16255217463183239668333074340143297862269242301821340286880959067015584147342092,
row (b23[16]!) [872579097,539377732,570568786,567212639268,551030925332,541329456,687496830983,558618511457,257,0] 3279615682827701264902930677710216626185574750913293,
row (b23[17]!) [822227041,541524010,558481098788,618752278535,687465369625,551131693128,584385169428,539234352,0,0] 429270441350218344533792614634911667780543835701046969924366,
row (b23[18]!) [554045482,318971911,687465399308,539131924,570572868,554386458649,545391698,525576,768,604242980] 41542151405653350230285629329135707223089657937515226931209351923141126089616135016,
row (b23[19]!) [545656914,587407367,671383577,618745970724,824770135060,554386457642,276987972,539231244,272,513] 8389379434660028977593057034612651924433500525791023975,
row (b23[20]!) [570822681,822288391,528648,655396,552172945476,618610599956,551131629580,558616428641,335677488,0] 2236164751622767222670234928614643830561532919139074830,
row (b23[21]!) [570822738,679741537,822280199,541212744,633594785611788,538247210,552180285508,36889,295041,20] 215445304610152160499451286421773218509583,
row (b23[22]!) [554045482,679576596,872562695,554352967705,584385120268,565432579854384,564341659213860,264352,0,0] 1319879028061146720738276670518630826524377363541,
row (b23[23]!) [541466721,838996050,688132138,618744938508,196644,335593479,539037721,558616413204,551114901576,0] 55710432281048950811019175454299525259774610628443803025574635
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq23 : b23 = d23.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified23 : d23.all (quick 10 blocks) = true := by
  decide +kernel

private def d24 : Array Row := #[
row (b24[0]!) [567371964423,281167969,805392426,551100284976,552238977049,671351874,618760642596,520,516,557185] 15746465763123949395295198175287015158066464403700747374437649385847589468354135348550580620224,
row (b24[1]!) [704917570,805455969,551232294954,567237869575,545394736,552238878745,604258433,541329480,263304,0] 1941417138250633998617171227625533449697183978056351281835757340431797186,
row (b24[2]!) [939610154,618756441136,532612,528481,570688658,567237746695,564341665499172,552239005721,192,258] 900811150954022357822655940523818713329064939938823105,
row (b24[3]!) [545184,281167969,538116138,584451235847,618745860121,687464319024,520,786512,552188642372,135240] 223797557948549231114748801535567529163006220761567051775662562002609692312538149,
row (b24[4]!) [281167969,704970777,558235690,552205419592,558631028772,824835096583,604243080,264260,80,525444] 16327082069665994490354130130830057221992411478753735502599812084176793367153676,
row (b24[5]!) [552373096473,544865,618760667143,142676016,558647870544,584385185864,671363138,805441578,525570,0] 3180560270036778661884565840265332665229096628749003483643158862802,
row (b24[6]!) [738471984,571501322337,558681456647,584385185864,309376124953,552188642372,551232290858,786468,0,0] 379176850096102207558118775345227453107882596137068169403347,
row (b24[7]!) [281167969,558039082,552238878745,962148220935,551131684930,589956,570688592,520,285376580,264321] 900825765972159862559959726802760900746393128499813329,
row (b24[8]!) [281167969,604373034,671432711,552205488153,567206379592,786498,513,541204528,570688532,545391652] 9663221102933374578039785906084692984985415948099688697860805832718669017373001172448144117392589634,
row (b24[9]!) [281167969,551232251924,584386285593,824776376327,541328544,621052033,552188583972,532800,655426,0] 137686674135950699157872371812361896811435222424191705692344592684499348480627440436038,
row (b24[10]!) [822284330,281167969,541360153,570564688,687270313991,558748469268,604242980,539295904,525570,129] 4024293133634357746719757813644850918876337275009960926117935631198,
row (b24[11]!) [872564772,552205488153,671363169,541458480,525472,570688648,553780266,545327124,285286407,264272] 4024498821875662403808855291213869257581885957091947353735890217831,
row (b24[12]!) [281167969,608567321,841981435911,551100284964,558647870530,687464294420,570560592,552238981168,0,0] 233462009730149273190126335432424933299532457445909131003754998599,
row (b24[13]!) [281167969,608567321,553844778,859136147463,551100252232,558481082404,671416340,526384,278660,257] 6050488563671228417379201302328311450640454270639433354642243,
row (b24[14]!) [608469138,554106922,671125529,558631124999,584396702786,824776426516,565425066811440,513,264272,0] 1961821632742513945026115447304731135499455501900393016302053139577254760,
row (b24[15]!) [939623444,608437394,551110770736,567271359530,309380333575,584254031897,539246664,545523872,36,0] 18233647435547356057208665837056908827262782315,
row (b24[16]!) [824786912268,320,554352903234,604250119,540929,570689736,551232294954,539246756,671354905,532528] 390375227910339383578161413805969553480891900170378349685927937267881153884999055876418310126241203702338102142,
row (b24[17]!) [553984007,805455969,551232294954,554352838681,604258468,671351856,584386281484,539234440,520,129] 1159424960176513969259728462279735783346973160152062372359099471222820955690953505763182402335,
row (b24[18]!) [813862978,538005546,554321510425,552188649569,584518279175,671416332,604246162,540960,257,132144] 71687297224490309269598261814952337457543277828438660653331503,
row (b24[19]!) [612417543,805455969,551232294954,671387673,553912332,584385175618,539295904,541335744,278657,132] 138333419415888770029096432350018655541609663008772875539475412673370422786268643627815,
row (b24[20]!) [554049543,545409121,552209678361,805392426,538198176,633595858305036,557376,655617,528456,135234] 138606696262564271800917142503981227470561228738188740542197477924443069366920003425070,
row (b24[21]!) [696120295431,604278930,539361305,824769073194,567206315020,541335744,570703938,538083400,257,132] 235007785707433014580622680893564580703638479715041596142786941756,
row (b24[22]!) [813844577,553947328,687464337450,584518279175,541229081,552238981168,538198148,604243980,129,66] 1972402138835838379018642452764597722612432805613193170437436045568396069,
row (b24[23]!) [939610154,604278809,528520,584400897090,558616416353,538069004,553811975,539231304,277020720,320] 3329334611667487639732178738873074334109471092151123
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq24 : b24 = d24.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified24 : d24.all (quick 10 blocks) = true := by
  decide +kernel

private def d25 : Array Row := #[
row (b25[0]!) [679804935,538316842,805455969,584386281497,552172945492,580851512444940,604250148,541343816,48,0] 302337900702917608701174871886356187209393264731368063490112262694757897178,
row (b25[1]!) [813844577,584522467353,655408,541328456,618777419783,552188706828,567271359530,538083412,36,258] 28099841584171723248081959025168491746362960010532531434544,
row (b25[2]!) [545656929,688153,824786886692,567212703751,552172920916,604274817,541343786,69255180,525570,320] 16606671555255857854164958956945040430316476162229465791299871584100636576357430,
row (b25[3]!) [839010376,604377113,687464319012,554336125994,545456135,551106543700,526656,567206355041,49164,0] 28148881438556429097203040890676476061241747703814758077554,
row (b25[4]!) [805392426,570822681,554327754849,738492423,551100162096,539246728,553975844,545522848,12,132162] 1981789623000723546728254545188863951444840082148258423873939860441969628,
row (b25[5]!) [893495853063,554045482,584392508500,554352967705,538069028,687465399308,532737,539246664,163906,0] 3352745812691763444302444146818206141868749373017141,
row (b25[6]!) [809650273,545685511,687464337450,584254031897,604250241,528,539295880,538198052,264264,201375756] 236339888574411055197144180839717298388604214724218493837144503139,
row (b25[7]!) [809640033,545718279,671174698,589872,538183752,580825742641188,552205422617,570574860,278688,257] 78390724089636788119671571223202030003094716937592619887413,
row (b25[8]!) [567371964423,738461721,554327754849,805445716,551114903594,343732699148,545525826,557313,526372,0] 39677853138818017998026434610242931694310087722478640819050961908747807356336438312,
row (b25[9]!) [872550442,538345556,554327754849,570691609,687464325156,545308679,567206412300,278657,514,139330] 4296578067496579068471366086065981595647226059388996146029658,
row (b25[10]!) [805455969,618764829738,687538749447,575012889,539231424,567206379532,558647873616,525378,139332,0] 16661836023520713256755579331322032913156511787657236720665938331806532687280936,
row (b25[11]!) [813844577,588813240345,618764829738,671416327,539231364,567206379592,551131742220,80,139332,48] 75959689988083811316309269518043664927652165693310445970043173220957093229871908,
row (b25[12]!) [575078425,552192843873,604250258,671162375,553943106,824772214826,572023207170096,269647884,513,0] 236984619063917156726608749878064670736366264788271515025629432687,
row (b25[13]!) [872554503,545542241,574769224,687465369625,135210,580851512444940,270528,538312752,552172945488,0] 128656200245704262437492062390828210143865728436915135892309,
row (b25[14]!) [567205367850,671371361,570761362,618877992967,554352903248,805373977,538183816,526372,520,163852] 1177406934563538563831293598933507598591475588881335676951228535650839284371107071336640645934,
row (b25[15]!) [671371306,584386285593,805455969,612663303,393282,320,550997409804,552172920868,541335600,540801] 16760906913514001437394959127766106308115451789289198526270011578238096249406253,
row (b25[16]!) [813844577,671371306,570626073,540708,618877992967,551131684944,554320429122,552238973964,264264,0] 28418731879538134227776304954442338560576209458529954120497,
row (b25[17]!) [721831411719,618764829738,824786912268,552205488153,567205240868,551165239344,545652802,528642,0,0] 16789854939274200772431696864096408816904244571762061978305785462672546824940337,
row (b25[18]!) [839010376,538120234,552192843873,554386489369,604242992,67620,558748483591,671352844,553918593,0] 60896422410115059942511166498306453402855875853585795288714605708080,
row (b25[19]!) [851993,554327754849,567205367850,552192868424,570818626,558647820295,270664752,538058788,655372,0] 28443982631605446363907942609382017759530107555440758909781,
row (b25[20]!) [939606023,545542241,584386285593,554352920648,580818233788452,589866,538189984,552238973964,48,0] 13872713846105622415434827039241052534949326539420298031,
row (b25[21]!) [679759969,608437290,824786886692,570818585,567271391239,539263168,538189956,270664784,48,67596] 238811456681392163251609097102557769384725449191908605001924924471,
row (b25[22]!) [813844577,289539114,687530360839,608469017,539231312,525444,570818626,567206412300,163912,139300] 239216354189962712186010948691867603611686858454694505064613366603,
row (b25[23]!) [593945,671371306,567371964423,538054736,552172978188,558681442340,805445729,283603175472,557314,0] 239019354290868166776724984615504861302659952354171150102315774819
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq25 : b25 = d25.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified25 : d25.all (quick 10 blocks) = true := by
  decide +kernel

private def d26 : Array Row := #[
row (b26[0]!) [608567338,688404,558647820295,335679513,824786912268,551106576420,540738,539100232,263216,264328] 239222833335640968793933127444779496682396115248871951014552077168,
row (b26[1]!) [839057415,608444562,552192843873,687530348569,567206350920,276119488524,551232290858,532609,48,0] 238804978146557588509559638507307016374233518537297229392517073774,
row (b26[2]!) [558815559687,608437394,671371306,805445698,570689561,525600,553811980,552180256865,135348260,72] 239832317771933089851709484439077836905234873173763402216208970582,
row (b26[3]!) [939623436,608444562,551119159338,335593479,526408,570492953,558615396432,567206354980,295044,129] 7529745207575087620670842408323542463319,
row (b26[4]!) [675547161,551119159338,805455969,627467927559,539295756,269647938,584392508484,142688292,540960,0] 28622295939205778336796595341183641661012898202399158670318,
row (b26[5]!) [813844577,551119159338,402735111,691791792153,604243104,584386217028,552238981156,49164,540744,0] 60335599975237885954525458454972977891692195502693538158986022,
row (b26[6]!) [675610649,839010372,551119159338,412392407047,604119076,553780236,270496,545523809,263234,526416] 506134370484884918564538924984058305964202658912538684895282556544030,
row (b26[7]!) [872564772,675553377,551119159338,584518279175,565425071001648,167839769,558647870544,553912332,0,0] 7528790443556802180011065055107315602450,
row (b26[8]!) [872550442,679759969,584385185864,554352903248,412386103321,538183840,283669217287,528,526404,12] 622562934942459614299239498250373000703609344812,
row (b26[9]!) [153191436,604405767,551119159338,671158297,554320404546,570557520,794756,539295792,553721892,258] 141853559313987832054454712325590903008378748291642816555842557966983951654735793472299,
row (b26[10]!) [704925768,813844577,618745860121,567237869575,550968049706,552306020400,335676428,528520,263234,0] 374296133976074617443662702536303857278779265896689346500986738688812,
row (b26[11]!) [541523993,813844577,618744938508,553912388,550968049706,687270313991,570708034,526372,295048,129] 2017255921145938989210665690321441396065135298387613403854122025251881769,
row (b26[12]!) [738480170,813844577,551165149196,584518287367,554352910402,270569497,567205331012,539103304,129,0] 2157942245387035255194246408572975273824485502852907818,
row (b26[13]!) [738480170,824786912268,554487056409,557063,553975844,558615302192,551100223560,552180253776,136,0] 240327702741125811012270889086636631409320731474332258840902390870,
row (b26[14]!) [872550442,567371964423,545542241,570574916,687264010265,554320461872,538183816,539049996,270465,0] 120292767081472889737457811252487351146159012069529501099805003240535,
row (b26[15]!) [545718279,704925768,551106529316,618777415705,539231368,824769069098,567206315020,528450,69680,0] 240459171046429754623269765247193844797112413852378704683043523671,
row (b26[16]!) [872564748,721825107993,289546337,553844772,402726919,558615300144,550968049706,270465,528672,514] 21087464808758609594588912823326332042851931224,
row (b26[17]!) [839010372,552373096473,538202154,671358983,554321453153,257,604111884,545394768,553812040,67632] 362440253645299641880752097500015881212492420330430320904647122259972328534,
row (b26[18]!) [738480170,859131938841,552306050060,567271366663,270496,554320414792,558616413264,525348,69680,0] 176897398998094053496557607865646728832565640838534233,
row (b26[19]!) [809664537,538120234,687513608199,584451246092,567212639268,558748501012,604244104,539231312,66,0] 152709213187261486731578876463566220241955540474412366714492138114012,
row (b26[20]!) [809640033,552205488153,671432746,590081,584518279175,580825742641188,532528,538183840,149516,20] 240660192265060258112190598019031220004018556346818931912132449100,
row (b26[21]!) [813844577,554403234858,570626073,540930,564358845368340,671137799,539234376,604373004,36,263328] 241067547576773420456570057669200530241987515725067106337283560275,
row (b26[22]!) [872458260,570626073,558618527841,567338409991,687513602060,565425071013924,538189984,541329537,0,0] 18204185172414296169716489253240555173370585115771710757456996,
row (b26[23]!) [539168793,545685511,554403234858,824786912268,258,584385175618,553914440,538189844,589872,655396] 1192912226971421990383733534130941207544679816833817757482517880931160139930482801989121989392
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq26 : b26 = d26.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified26 : d26.all (quick 10 blocks) = true := by
  decide +kernel

private def d27 : Array Row := #[
row (b27[0]!) [704987143,805507114,554327754849,618745860121,552205361172,545522754,551102324784,554041356,129,0] 142300513293281662002309102730292822981687175562641881500289373283819283699873255969561,
row (b27[1]!) [839061529,554403234858,153191436,553914528,538058788,687471640583,552306024468,520,590082,263234] 43206425667685995475111608527037471199852896638441379436844162532119,
row (b27[2]!) [939560985,567205367850,584468013063,554327754849,552205361172,545523760,550997395468,590084,129,0] 89161749998713929253763135166712062382484248421154299883213628,
row (b27[3]!) [675561569,567275553834,833391509511,277226754073,539361300,302139404,48,570688584,538058818,576] 3428716741288687719707634024377866744468768692089898,
row (b27[4]!) [675577881,331824,621150250,824801566727,264,558615382052,270671969,552188706828,584250886164,513] 241683510627931918918297482837628389911052333813612587815564620621,
row (b27[5]!) [675553377,538251306,841981435911,552305987609,618777430028,269551636,558616477744,570564688,129,0] 38941634996771436576168181673079313349145963342,
row (b27[6]!) [570757266,635924779050,552305987609,687480079372,833425031175,564326658285588,295048,528513,66,0] 2030839103872952540967958426891219684573492759853242040454230470399134575,
row (b27[7]!) [813844516,554487056409,567275553834,604119047,539164684,135240,687465399316,570688592,525584,48] 2032565382900336235460772818869107076137585032282368181279943793511678804,
row (b27[8]!) [704974873,813776903,618744924196,528432,553783362,551232251924,552188649569,196620,295041,264264] 3440631390202571817209228905319542231365746870870882,
row (b27[9]!) [813844577,738476039,567275553834,541458480,302125081,584386158612,276119488524,552045985828,513,0] 21771494529734279709864260141773162993799639850397646844937311,
row (b27[10]!) [939623436,545591442,554321510425,618744909866,139300,292225622023,587473025,538214420,526416,66] 110467830781329386313678827782427065404504,
row (b27[11]!) [621182983,671420458,545409121,541261849,824772206640,598417928685588,538183816,278540,539231268,0] 2029157463180109322623542935836751101059870251469676243945283851131732762,
row (b27[12]!) [704974873,635957288967,541458529,257,538189970,824769030164,270729252,285280268,552041783344,520] 242100107668365323951710108172758031255503490412244747424951005974,
row (b27[13]!) [339870762,839057415,635925831716,545409121,539103304,285280268,541458457,551106543636,640,263216] 515847578198883364951802810527417562550491621985850712022911559658257,
row (b27[14]!) [962148220935,545591456,620892202,554352967705,570557460,552188609548,538183816,276973604,263234,0] 176668596671775415864142473786053122285225257836,
row (b27[15]!) [539299865,822280234,604405767,554327754849,703963462680588,572023207182372,538058772,570560584,0,0] 2821900607492123387529358530057267500520034574781921346872389419468963857224,
row (b27[16]!) [704974873,822215722,604372999,554327754849,558647873602,552172855316,564326691815436,136,81956,0] 1895062252693325525669876146623009514901626486319346505,
row (b27[17]!) [738492441,841981435911,545591442,393252,276090142762,554321453153,570695809,539017228,20,525378] 4678719807713322829474181590629460039058772028153525102,
row (b27[18]!) [756191117319,553979946,541491225,824786912268,545538084,557076,552172916808,513,270671952,132162] 336396667324155523016756144447239878546630922795111920598343486194493,
row (b27[19]!) [838995993,567275553834,756191117319,554336133217,393228,532500,550982721572,552172945488,258,66] 1119915680239686828299993964366136635031927614,
row (b27[20]!) [829064036394,738467847,552306020377,551148458056,580818258954252,277168096276,558681442340,544,0,0] 3445382094115088429125509988237976381182749245360796761,
row (b27[21]!) [809697322,584468013063,539100172,567212642401,545409092,551265837076,618745860121,655408,66,257] 2846585715985240277483582962405386874908521412289457724481021985403899622212,
row (b27[22]!) [809650248,704987148,309376124953,604372999,567205363754,538058788,565432579854384,545358868,258,0] 2739908456724293192415739158499898253401459112215841732348767,
row (b27[23]!) [809650273,756184813593,551182012458,539361352,567212670983,263304,570557452,558647805972,68,48] 11694205925966631492493759431717915562396534958554139497
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq27 : b27 = d27.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified27 : d27.all (quick 10 blocks) = true := by
  decide +kernel

private def d28 : Array Row := #[
row (b28[0]!) [833425031175,153191436,554487056409,551182012458,552172920900,655432,570691713,553912356,589844,0] 205283157502677662297450282106477904785154846985924582188670501871068645101037943507792709,
row (b28[1]!) [721827203097,813844548,618744909866,552046003220,538263564,567338409991,541360320,132132,48,258] 5562958987405627687528103190166721275891633146248654655810925400949574496,
row (b28[2]!) [738463769,813844577,551182012458,554453508144,552172945476,570557460,302129159,264228,553715724,0] 2871021229716114741975113125452796970832721182061257486180339156928024073065,
row (b28[3]!) [545685511,738463769,541409322,824786912268,584392443924,552172920900,270606384,553780260,525444,0] 24471662200123190190154084675340749299301503069220597649030893099416899446635639610,
row (b28[4]!) [545603591,738463786,541458457,153191436,839000084,552180253732,564326628925488,553911364,160,66] 135025193600716960254113409629195685829746521915479635872490304357179,
row (b28[5]!) [675561569,538005546,570820633,833425031175,552205419532,327840,580818233788452,604246160,72,18] 752520045831977486643236444160431753789718756477,
row (b28[6]!) [86058,679755783,567340532748,859131938841,526480,551102349330,541392944,192,618752246820,263240] 51842514953620245032502839716539359759167,
row (b28[7]!) [679772244,404787225,872550442,554327752801,553780236,584400838663,538185888,263234,539164720,18] 1936922450612215120810147325355053519386539425542792314,
row (b28[8]!) [541460577,567275553834,618752163847,824702963737,552205439048,525330,570704064,679740496,163852,0] 242810476047025683925522756858649748985963325704219444413496113938,
row (b28[9]!) [833391509511,671420441,618744926250,552188649569,551234379824,584316897292,567237805122,516,36,0] 4224772893250388874323264291729433524374592176462927437732265409126722517779,
row (b28[10]!) [541460552,620889130,558547124231,552180273249,584455430162,671156236,805470233,525600,263204,272] 2348752096467376448974024063556677378036472573515385832404404040739,
row (b28[11]!) [623055602730,805458017,696086773767,552238878745,266432,570820620,276119494674,270384,540738,513] 2043395690989853275387424030390083855470928808244016059725944248346950427,
row (b28[12]!) [269635626,608569392,833391509511,567208452193,36882,552205484044,570753049,671367240,525378,129] 29083200433201821757608222388075594751862127381479606532892,
row (b28[13]!) [608569369,671432746,552180273249,824801566727,598410478503948,567071016996,551102324784,532768,0,0] 874860190853255808575944676725660052697222005215185877418611306146159877105,
row (b28[14]!) [822222945,608569369,551165251626,655408,558513602567,598410478503948,552205419592,266306,270372,0] 6336946221397851833154451931537131111218044368198908696,
row (b28[15]!) [567340532748,551165251626,721839792135,608469017,272697392,558615269394,80,786624,539238529,136] 3740672326431283446391315064315063002270050122950071009271522925256269445917,
row (b28[16]!) [608569369,335695914,859136147463,552172978188,266288,687471628306,545538145,132168,553812034,513] 3461141655279666030991253014341801945180431177562910,
row (b28[17]!) [809697305,621152292,276975713,687496830983,537989162,570703938,558681424914,269623344,160,526348] 1466903122461141958367436862947879346236054998034,
row (b28[18]!) [618744926250,679804935,838930457,553811980,266312,554327704594,551234388004,285344834,539164720,0] 12880186951466983989801792816728988541010158050398069198306656807772,
row (b28[19]!) [872566826,567340532748,554352967705,584400838663,552038633520,696054253604,551102349392,270354,0,0] 3798708948232354697696232444913765819517425135427414874,
row (b28[20]!) [813794322,541460505,704921607,618744926250,552205426768,553715748,537989168,266432,335676428,72] 578035060280402750416680972001346263550737740920090311715375703399629964134,
row (b28[21]!) [813846625,738463786,584520372249,302071815,554386457618,580818258954252,537993264,552188649508,0,0] 25337794002395390811410495106425967408188050982174453983216484,
row (b28[22]!) [538263594,567340532748,824835084313,704716807,558615384130,565432579854384,139282,590084,528672,0] 4196805100416487724763711077767764111479238905594515446156250791224075846121878614,
row (b28[23]!) [839012424,554403234858,618880077849,671358983,558618477586,539231244,538058820,553812034,196656,0] 2825431756020391954334867860043653438716067807827035745890417911129219200087
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq28 : b28 = d28.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified28 : d28.all (quick 10 blocks) = true := by
  decide +kernel

private def d29 : Array Row := #[
row (b29[0]!) [538071082,584468013063,824702963737,567340532748,541335681,545522756,552176001072,738492434,160,0] 2825432246352246972884531889496834901400235542239406426682251676332115590157,
row (b29[1]!) [404849676,838930457,635927921706,283669217287,551165239314,687480053796,558615384130,526496,516,0] 183038821521056583718875758337344045482474249504320600,
row (b29[2]!) [822153258,552180273249,404787225,570499079,738492428,554320429136,545327152,335676434,538185864,0] 3128298326279207486185610900698107024724885763149333600,
row (b29[3]!) [893495853063,704909337,567340532748,551106449426,554336190506,532560,552172933192,67620,288,129] 11676243517082674846252154623882826171298537871444608099,
row (b29[4]!) [738476074,838930457,541460577,567271366692,276905991,552172933192,572025354651696,525324,163858,0] 1302048906797323361089621436738812830446697465090475106,
row (b29[5]!) [839073799,558237768,142673968,687480079372,263300,552071139353,618748052522,538189860,532800,18] 12459406906956083656017728229640850329241093579110592514582685164633,
row (b29[6]!) [872547370,558237793,558647951367,526348,584254031897,687471628306,551102324784,285376580,263240,0] 53107036590661849494952069219433860844229597161198224310375454,
row (b29[7]!) [558237793,893495853063,704712729,302186508,550968049706,272777282,565441169793060,18,264,532737] 56618856253355215637882887392501093541070885693636326581732451,
row (b29[8]!) [841948925994,691766658066,558647951367,618880077849,584385103884,272793672,327728,139284,514,513] 12598610019192723486945501870001117634208630766174143533,
row (b29[9]!) [339870762,635932147719,558616432737,962141917209,513,584385175570,539041840,541360258,285409292,0] 137423582167352686075783326129495038518080,
row (b29[10]!) [151594,584455424025,558748501010,756191117319,554352903234,538083340,139300,802888,264272,526593] 1151365661003769095330517218091429673566313519855,
row (b29[11]!) [805458017,553980042,593108221959,554355064857,539100172,687270301714,590081,551106447408,278688,0] 22149108434884620784734040141624239638041724930082765454677192667922,
row (b29[12]!) [538216596,552243200025,554336135265,570695687,824769005580,553911336,612761636,196656,655440,66] 1199972128829595414849287530639414598747317815785670552605034464210489477868,
row (b29[13]!) [608567321,538216596,592990896135,567208454241,552239005708,67620,270416,805438482,655617,73776] 1351920976400919624303882194691962896922713829758249093447724906188923663131,
row (b29[14]!) [608471065,567208454241,687538749447,539119656,545456146,570818572,551114932290,805438500,263248,0] 4362621473037379279126556992895812228207192468736823998615636828097895883501,
row (b29[15]!) [304283673,813846625,584518287367,687464319012,551165241392,272761928,608337938,526348,540712,272] 69730117692253250053599755162300690874791234903652218606433014,
row (b29[16]!) [608471065,276975713,721839792135,551232276520,552172978224,567271368740,558618510354,805388300,0,0] 5504008712450345820190315414545933874241354849264405060811236294346914292501,
row (b29[17]!) [608471065,285354081,962148220935,263204,551165251624,276956178,558618542160,539164684,544,540738] 6265142107902336790208015762552215257220830352347390750,
row (b29[18]!) [587661324,805447748,541362201,551106447396,552176059472,687480020999,604243092,532577,167845906,0] 25006033670527042816116961100719137052708195404317164595675341038502549158576847901,
row (b29[19]!) [962141917209,587276295,604250260,554336135265,520,552172945476,538247208,311520477196,266258,192] 2291884055488048373324895826094400853076834818829093862362932195819224103972,
row (b29[20]!) [554336135265,620797959,939593753,135340068,584392527938,538247180,545556672,260,269647890,526384] 1063047872027849447992458718448034298596145664658541656,
row (b29[21]!) [822224964,738238471,551133794376,554327769168,552238878745,570688524,558618477586,402720816,129,0] 74806166256581454887358704579674740692899537498278834804585165786201,
row (b29[22]!) [604262538,805507120,578895879,541335618,567239902220,671125529,539361377,551165263890,269631560,0] 39204991130989144119781368392773816893860787948991223872783865283579589590308236221,
row (b29[23]!) [671385625,289548385,584459632647,805438504,532516,567103522828,538120240,539231312,516,604373010] 156400984938451816222257283544943583017824724097141838419387548663187273857573014281493343630214921139709199217
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq29 : b29 = d29.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified29 : d29.all (quick 10 blocks) = true := by
  decide +kernel

private def d30 : Array Row := #[
row (b30[0]!) [612651168,304287769,541206625,570695746,567338377223,539049996,687464288274,805438512,538247312,0] 24650269497548885150626202860264750181898280327490555676987658718803230434038489988,
row (b30[1]!) [608437386,579096768,567103528967,824772232210,687264010265,551133790220,539361360,335676464,264,0] 32061093474697862802782813936340220620425068452746275941123112930621226949137279934,
row (b30[2]!) [623039883312,671371361,567279779847,584254031897,539115556,304283660,805438504,532864,525330,80] 2404112974361638036443461335652303549385827054093320048050288974470176729507318616218523581240208,
row (b30[3]!) [289548385,608471065,553811975,75534354,552172916784,584266614796,671170600,794816,327809,525696] 49283577452490257783303176196316236662448540509492722600723954503902323985810850705,
row (b30[4]!) [608471065,805447777,558681473031,525352,687464333348,584405091394,514,554041416,276959250,196620] 3768949394555481029412501452447640312024423318813943876979321130978626837382,
row (b30[5]!) [704710221831,608471065,570708106,805441633,558615396432,551232282660,526528,135284748,276891696,0] 52454994404164053191471042756184903798840230095969268995204031,
row (b30[6]!) [289548385,608471065,962156601351,551165263890,567212639298,552104673292,570572872,132,532516,257] 79371432365999496523736085982983076038541186870592878500570047,
row (b30[7]!) [738494476,289548385,593041178631,554320429136,550968035376,552305987609,567212639300,805380114,0,0] 6797398768348571776283001169725231403689605219578436588,
row (b30[8]!) [289548385,612761607,304222233,721890068492,539238480,567071019048,805453860,263216,525378,528576] 1296056801417125772388883496532685076517191907308469153,
row (b30[9]!) [612651137,584585332748,553789537,824801574919,687498924057,538189890,539103280,528528,263204,40] 6416405509976291093719219806578254459043505053635698609843832875080165476629818346,
row (b30[10]!) [612651168,962141917209,553789537,201375751,551133778000,584385183756,567691732623378,526404,264,0] 108597785734410625762708801292755827945617043967585040091655147,
row (b30[11]!) [738494489,539250785,584266620935,554320429136,551165241380,833362135088,567071019048,402671628,0,0] 56472439845958377493566047820323132696380965546618037100891092,
row (b30[12]!) [939623436,604262538,304156697,532800,584392589319,567624119427090,553715752,525444,539100208,36] 14452956134967939001365535907026433532832759297430305890159627111555771295905793124,
row (b30[13]!) [620898340,939597831,545542241,567691732623378,584254031897,552180269124,551133839372,160,263216,0] 24635371001581387244225646779866860571152146683657142686803045,
row (b30[14]!) [687906823,872550425,570708106,528450,558649967684,551106543696,552306050060,73764,263216,196626] 38695907249306053124774102974556582651717624824375347707298917,
row (b30[15]!) [558235745,738494489,584400906308,564393230223372,276090142760,833374717988,75546631,260,129,514] 449704780143997744371293651702941757957448282017897388383619143818200,
row (b30[16]!) [570769546,939623436,571534869576,552071139353,604114984,36,283669217287,558615380034,525572,18] 102571254299079704978469142983362575400939186440974264532065384,
row (b30[17]!) [558112865,738494476,584535056391,558481084464,343735836690,272771152,824702963737,539231392,513,0] 449704770099337590963877277438574981026243379599235004003672185453671,
row (b30[18]!) [557983841,872550425,419471367,671385680,538083394,545456164,570557512,552172830732,270404,266258] 101114915609265125736983961904438840241434328225031740626123880,
row (b30[19]!) [545558736,807502868,704913415,541392921,603998220,144773168,564341661304872,132168,553911330,384] 2918687141736716115244351157371356655416263570345718695,
row (b30[20]!) [673464417,545653812,805445639,513,618777415705,553912396,516,570691776,335691818,276987986] 168206354785070563437920099763376,
row (b30[21]!) [673452129,558749534244,805457962,553918471,551100166192,541360153,604258464,570753160,192,0] 1234725530821548562370403757951318922149970966658375393215666,
row (b30[22]!) [673468513,558749534244,805445639,538116144,584386220057,553943116,554386473002,604250272,0,0] 422320412500222591581798967245154000012608690,
row (b30[23]!) [809648170,673464417,394322,567212670983,584386220057,537997360,302186516,589960,327716,520] 730992326943404719656052471851575674032
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq30 : b30 = d30.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified30 : d30.all (quick 10 blocks) = true := by
  decide +kernel

private def d31 : Array Row := #[
row (b31[0]!) [673452129,618879035412,813778980,584386232396,567237812231,554386489369,132,538116144,272,0] 1068535569851061477904210095231299377910278681467754028432320551191729,
row (b31[1]!) [805486668,541343841,689677832217,538185810,558647934983,618879035412,553918596,264328,544,0] 148420403277402025280027122930323228979920275088314068507821241,
row (b31[2]!) [673497164,541459498,335708167,604114969,567208452193,147492,557076,786514,538190016,532738] 512801482658865026708287331482465433840749905077,
row (b31[3]!) [822247500,541459538,689677832217,589968,551100223536,201369620,272769121,570695687,532768,0] 730867874063221433715498470411308381361,
row (b31[4]!) [673468513,805449810,604374058,558681456647,570689561,554352918600,270384,540708,525504,68] 30012396247150997421484388380919115872263451811798807741637,
row (b31[5]!) [558112865,604374058,689677832217,805453831,551131689042,570703940,545525920,264264,192,48] 30233075631342718025086910269287298773579880394073581814990,
row (b31[6]!) [673480729,541459538,551169441834,584392572935,567206359137,824801566740,545538084,589872,0,0] 255053236764982148568875145017252521421898042401721743923015070898,
row (b31[7]!) [809697322,551100231728,689619174420,570819666,553975815,604016665,278596,302137416,520,160] 732113944338087718113580528520629597363,
row (b31[8]!) [673452129,302133330,567279779847,824835090452,541329433,558749519920,604127268,557328,513,0] 18063568072641005357361780952893414872051102412117779681197389024081788228613301,
row (b31[9]!) [833425031175,689644310553,567206359137,604374052,538083348,528656,570691666,335691818,72,0] 3624018531814764495706471696571092994568326973259773213541996180662,
row (b31[10]!) [541459538,285356129,689677832217,604246058,824818343943,302186516,570695748,540930,520,513] 152014096065852170829763044221520529399197389717443495161767922712195221941702843434181,
row (b31[11]!) [318840839,567206359137,805390372,673255449,604374058,557248,327700,528528,545525920,525576] 30723474257033866282643411057655487288548307472433239033045,
row (b31[12]!) [822227041,689644310553,570691666,604374058,554321461320,558547124231,525348,335708180,264,0] 51538399879905400919077570168633201252741744592696500,
row (b31[13]!) [872558640,553914465,403744788,558647885831,689627537444,551106543698,554321510425,557124,0,0] 51553014890702843499276887757664524525698080533656759,
row (b31[14]!) [558170154,673460321,394322,824801566727,584386281497,604274824,532612,144,537989168,278564] 3680061561148288487321123587518214769036435069648074,
row (b31[15]!) [673464417,608321578,281182290,553943047,824835084313,558681428016,538058772,557441,258,72] 30993193510242438884484258139216498122016748574351674062008,
row (b31[16]!) [673460321,570819666,541329433,567237877767,551114903594,589872,163860,147492,786500,532800] 3901064436617071242200771969777589084743012516011392326487694080077702005002351801,
row (b31[17]!) [541459538,673460321,627350601735,584451231769,513,567237812292,824835090452,270680100,48,0] 2198206473293738439525488264417972410350149945994394179050093547559597242,
row (b31[18]!) [673460321,567339454506,558681473031,604016665,551131680850,570689556,541343936,786504,136,0] 31311952620724463895152999434123620065926020481709349307604,
row (b31[19]!) [673460321,570560594,604291079,567339454506,554321477657,545456148,824784789540,538247304,0,0] 31336472534763297215694835887140888208020733322412655916226,
row (b31[20]!) [673460321,618879035412,587530247,805503001,538198052,554352910418,545523856,135240,163908,0] 445666507663947892331843857610687203405477059,
row (b31[21]!) [673259556,822222945,541459538,604254256,570560537,558681456647,551030925332,264260,295056,0] 31213872868126412210894325342472105048047172571367725245620,
row (b31[22]!) [859144527879,673460321,403785764,554386489369,618760638506,567206355012,20,538116144,520,0] 31238392799686856010374644004010639304327553484190277186748,
row (b31[23]!) [872458260,673460321,541459538,558631124999,302125081,567206412324,537993264,570572868,136,0] 263076226934521053748965313298156479558316902073116428484900566203
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq31 : b31 = d31.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified31 : d31.all (quick 10 blocks) = true := by
  decide +kernel

private def d32 : Array Row := #[
row (b32[0]!) [809648225,689644310553,584519337996,276873223,567271362602,551100293140,604258340,532640,0,0] 2094904866075101211196026623861404480701,
row (b32[1]!) [809697305,673521700,584519337996,49159,538054698,558616380436,147524,589960,540960,278688] 3750213648104311824835285819864064386618602683380926,
row (b32[2]!) [813794324,689677832217,567339454506,584400969735,272793682,541329456,295044,576,12,525456] 39561322603150309589840078746030558175643899252171914989688883179427511879396766911,
row (b32[3]!) [689644310553,541459538,584400969735,525444,805405708,604250132,520,553914410,264368,327716] 639214027335041574878527817389178862408517999149725285740609621034103464852763721190081777,
row (b32[4]!) [545570823,541459538,689677832217,805405708,525380,584386289684,553914410,604250272,132,144] 58754566914331582382661626927655978010594369001232533111723303000982172892,
row (b32[5]!) [822288391,618879035412,689677832217,554321461345,570691666,276959280,545554500,163852,513,0] 10370793658815620882591462742182990299976440455376421393637860752572,
row (b32[6]!) [673497100,541459538,567279779847,558616416353,570621972,551102332970,805376025,604119076,0,0] 31434695923775090398474556587599138718658497074137634178269,
row (b32[7]!) [541459498,587538439,673285140,805441561,525504,545423428,618745962532,266322,295056,278540] 31459215849495236627236909701391470558243904497950981620958,
row (b32[8]!) [689644310553,822218794,584519337996,344080420,554321453153,604143623,266288,20,532672,513] 10371822099212986508286969431933261981318753485383378654299306394804,
row (b32[9]!) [541459498,551135879250,558616432737,553844743,805384240,604143641,655680,514,570704002,264] 20367365203594294157785316682698598702482983649257362052590833,
row (b32[10]!) [575013970,805457962,671416345,567212703751,539263052,558631094369,538058800,264352,576,260] 16100728118967882710498617672071173381466624049871299825,
row (b32[11]!) [790553,539362380,604131370,671358983,570564690,558631094369,540960,525360,327840,270729252] 29740105645679864064810633671448526306525,
row (b32[12]!) [704921676,545653842,604131370,824835096583,541360264,567212640353,539234329,525632,258,36] 289440675937524309665119022759099540730136073437,
row (b32[13]!) [839000146,604374052,552180273249,545587207,671367244,567208509482,554321477657,538052656,0,0] 50381558107084948663,
row (b32[14]!) [704909394,558236714,552188649569,302123084,618752163847,824835084313,264324,525632,520,144] 7287396729459594315285388029934840,
row (b32[15]!) [675577881,822247500,570819666,558616428641,335593479,551030925332,618752247844,539234440,0,0] 2540383762324315313,
row (b32[16]!) [289603626,570819666,553791585,687538749447,552205357081,532624,528544,786562,589860,525570] 402964732343256579306373483811029594973146478833013787119918675657990,
row (b32[17]!) [612762660,671371306,805449810,584392523783,541360153,540769,539131972,538183872,327728,130] 3773610498622532907394892270328080446934915963983111,
row (b32[18]!) [704716807,558749534244,567206359137,539250880,551165233200,824784785450,604274713,528648,0,0] 53668002507005939127212838627582149896,
row (b32[19]!) [839004242,604374058,558635288673,320,687471640583,554321510425,72,553812036,539115556,513] 450550240982982741622888234964711265695974594,
row (b32[20]!) [570819666,558170154,618781607961,687270313991,805449825,147524,545523904,525472,526608,264] 31851391109611408999459200581985346249659053747347795365070,
row (b32[21]!) [558236714,671420441,270676065,604143623,545343524,525504,805380144,570704002,539263120,264] 31973990764584821676121089574060754310260136017838479508757,
row (b32[22]!) [558236714,805449825,584459632647,618777413657,671354962,539246784,270696516,532528,525348,0] 3823290861088117160474391072452591087672582838682906,
row (b32[23]!) [394282,571507607649,612646919,805470233,551131689042,570691776,687465369648,539295780,144,0] 3832059871256896303183479768571170356613655602285850
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq32 : b32 = d32.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified32 : d32.all (quick 10 blocks) = true := by
  decide +kernel

private def d33 : Array Row := #[
row (b33[0]!) [813858898,557975649,604374058,687270313991,570753049,538214544,539246732,270729252,68,260] 458210678582489559993350254071191108998661408,
row (b33[1]!) [558236714,805449810,618752294919,687496826905,545538145,539234496,570753154,551100162084,0,0] 270699892509663111537712040786135692169677554433233642603317185742,
row (b33[2]!) [805449825,558236714,558664712199,584451229721,655442,618745970724,551106543684,539234376,0,0] 32317269803685742399730173276008556482107687993228841190678,
row (b33[3]!) [805449810,558112865,552238878745,704921607,604374058,272826416,264336,558647871556,525384,0] 3855441777141404222610438768290993561507512560125201,
row (b33[4]!) [839057433,545653842,552188653665,558170154,604246176,687270313991,551106512964,258,147492,0] 54830660926697067233535458530881500393,
row (b33[5]!) [558236714,738492423,805449810,552238878745,525570,558618511408,570703940,276971617,72,160] 3858364780764515214148021838408973161447887042923797,
row (b33[6]!) [872562730,570819666,558106721,539263116,278688,687270313991,525348,272762905,270528,532548] 6531372375104493248667570930980,
row (b33[7]!) [570819666,687538749447,805453866,553791585,552209678361,558631125060,604112916,516,513,258] 18379877522092021676542577819238372864294637650702632918725339120937,
row (b33[8]!) [554042410,539267097,805449810,627350601735,564333069275184,570753168,687465399316,528576,0,0] 3875944874949440414310129182110104919443002179464490,
row (b33[9]!) [813858898,285356129,567339454506,552209678361,687270313991,144,541393026,589844,557314,513] 3885038587456457060308772037748264212261641153162540,
row (b33[10]!) [688193578,545558610,554321477657,552188653665,824835096583,604374036,270404,557186,525384,0] 55246045150820109109689175295257478443,
row (b33[11]!) [822227041,671387730,618745987097,550980620330,552307073044,558547124231,570695810,516,320,0] 463786290858237634469703254798121610667834572,
row (b33[12]!) [574752793,805449810,687538749447,554042410,539246689,558616428612,604246176,551131742228,0,0] 261234691204537680433722248517995726584377923193537844,
row (b33[13]!) [554042410,805449810,627350601735,588681248793,552176074849,270466,288,671416340,69680,513] 3905174916755736541964868024659000498461146511840564,
row (b33[14]!) [302133330,539246689,618879035412,588746197017,687270313991,813842500,266432,553912480,513,0] 466921908214206041458106052549809945524045113,
row (b33[15]!) [575013970,552188653665,824818343943,671352857,538247210,567212640324,590084,532672,294932,0] 275862030277363684324887949130283478210315357747579109135339310277,
row (b33[16]!) [618879035412,805449825,588681248793,687513608199,525442,558618542162,540936,539295888,68,0] 26345927744617766548504403101852245315410283879372476108541205,
row (b33[17]!) [574947353,688132138,805449810,558631124999,604374036,539238497,288,270729264,538052676,72] 3925593864449280150535632105710152048582231054175430,
row (b33[18]!) [822227041,575013970,687530360839,618748067882,552205484057,558616444996,525576,133192,20,0] 55827663008608342094213532065681726695,
row (b33[19]!) [738476074,575013970,567206359137,558647885831,824801562649,276957204,266288,526656,525384,0] 3928516868072391058996346617560555510582636528252182,
row (b33[20]!) [872562730,575013970,285356129,309374029849,687270313991,276987924,538185920,540930,520,514] 6650224285045300738118427608381,
row (b33[21]!) [833425031175,618879035412,570568786,671420441,538052680,541329505,540708,539246752,295056,0] 277473239036292362741871013014873772835282808042695571617605469405,
row (b33[22]!) [539299865,567206359137,541459538,618752294919,805349396,538214592,545538178,671162404,544,0] 12787805451477768226861390297346068287898639501838097162700053,
row (b33[23]!) [587276295,604374058,302133330,539115617,671420441,285409316,805439508,525472,528648,532738] 6670042214197320338836130403519
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq33 : b33 = d33.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified33 : d33.all (quick 10 blocks) = true := by
  decide +kernel

private def d34 : Array Row := #[
row (b34[0]!) [704676700167,805449825,570819666,539299865,554336190506,618752247844,538183728,532500,160,0] 470479390219272362658737202034078369590897845,
row (b34[1]!) [822227041,541459498,552243200025,671383634,584392572935,532738,550965944368,589968,20,36] 12601314889863060821617991474079858387470165177,
row (b34[2]!) [570819666,608452650,567206359137,671137799,552205484057,813858836,147492,538052680,260,320] 33249027215301901163209175134453059730597281609401953598712,
row (b34[3]!) [608452650,545653842,567206359137,824818343943,584388315161,538214420,526600,655680,192,36] 1524428125787895332192866789449158910013595114220422338,
row (b34[4]!) [608568362,311436,824784789511,272826393,545587220,687471675428,553781345,526496,557314,513] 56201457864565739505983792435486602425,
row (b34[5]!) [608568362,551131689042,824770072601,601572442119,671367265,552176074824,545523872,327700,0,0] 56243736552345911571345918679136208068,
row (b34[6]!) [623040954393,688132138,805449825,558749534244,584400961543,538247298,539262996,48,264,72] 3972361922414291558007131454309905029739693249993909,
row (b34[7]!) [822227041,608568362,687471675428,558681456647,552205484057,270680136,570558484,48,260,513] 56492277090852341758723042861117777082,
row (b34[8]!) [608568362,704970777,143442,295056,551106576404,558631094369,567206289444,539234352,786439,0] 3975284926037402549108959630601201659153458508647609,
row (b34[9]!) [839004242,608568362,558618525793,671416345,553844743,551114901576,264240,552180285460,36,0] 56450738711316401737251857399386784954,
row (b34[10]!) [809664537,553791585,618879035412,584459632647,671383634,552188706852,136384560,525570,520,0] 261038807918957258880855144274354829513315435232892125,
row (b34[11]!) [809633817,598401,567206359137,671383559,551165247530,570695762,552188674116,196644,48,20] 476678485401637789690765821963975389258630392,
row (b34[12]!) [790553,604374058,567206359137,558681473031,687471675428,570703940,539263168,513,73748,130] 808115051779059756303697,
row (b34[13]!) [809697305,539111521,567339454506,604291079,671172644,557186,545587344,538189984,264264,20] 56908989971150848344007406270540575965,
row (b34[14]!) [809633817,587596872,539111521,671416327,551100252228,604258346,545554514,276971556,196628,0] 809296796396339951830354,
row (b34[15]!) [790553,704676700167,570568786,604374058,545523809,552188674116,551165233200,277020708,20,0] 806934468674850193239222,
row (b34[16]!) [688210,545523809,604374058,809697305,75546631,551106527268,539262996,553975948,285345860,0] 807524764556075867337919,
row (b34[17]!) [790553,756191117319,403744788,551131689042,558616428641,553975844,570703944,133188,526496,0] 6788915891808465916946030802181,
row (b34[18]!) [541459538,805449825,344113159,687465336857,525354,604246146,557248,545538116,526356,540960] 154247147486765129431546914570709042252894066127994003786572087059558696198,
row (b34[19]!) [587538439,805449810,528481,618879035412,552104661017,551131693124,655620,532752,264352,130] 474588041597568214244037283188490137214387463,
row (b34[20]!) [688201735,558749534244,805449825,541360153,525354,539234352,584400898116,618745987092,192,0] 2192008065852661906411805741521164366099471052771444516023474,
row (b34[21]!) [704978964,567339454506,805449810,144,558547124231,554336127073,539234329,590082,288,525348] 2191370547710584700269839660259564614854358685597021245682873,
row (b34[22]!) [612548615,552188653665,403771434,805343257,570695762,540932,538247298,288,541329600,655380] 107271681424615833349036236552446247390710525311014838337208525559047,
row (b34[23]!) [805449810,567339454506,612679687,552176123929,554327752801,258,671416356,570558484,513,160] 3992825056590035397009829487148434033224858820277508
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq34 : b34 = d34.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified34 : d34.all (quick 10 blocks) = true := by
  decide +kernel

private def d35 : Array Row := #[
row (b35[0]!) [394282,688160775,570568786,824835084313,627337988144,541343841,270696516,538247188,264,514] 24890596419310284064592445603605096913480111871878438719134898,
row (b35[1]!) [822227041,570819666,554321477657,552180269124,272762928,687530354708,612663303,538116132,0,0] 254523283971246812781628292452868678143768437944,
row (b35[2]!) [541459538,612417543,567212640353,704909337,285282346,539263116,786452,538247312,258,196644] 17910483809491871913051891411348269066673294893282355229236409,
row (b35[3]!) [839004242,612762660,554327752801,687530360839,567208509482,552071139353,538198146,264212,0,0] 353716650165125758975860334442900831625487582394,
row (b35[4]!) [813875207,618879035412,552188653665,671158297,538183752,528672,570691666,528,335677476,192] 4016206934598357894187360583637544250062819744154887,
row (b35[5]!) [813891591,553791585,394322,557081,671400004,604022804,552176091208,551165233188,264336,516] 4019229158776051123116976761007159038534899329926466,
row (b35[6]!) [541459538,587276295,285356129,618748067882,687496826905,794754,327700,551100284964,526496,0] 57156891138090792829068786359571879177,
row (b35[7]!) [688132193,833425031175,570819666,538198156,552205357081,335587348,541229128,589860,130,258] 472148645378732269710334802781661577399856307,
row (b35[8]!) [813778980,553914465,75546631,704970777,403744788,538214468,604258444,541329600,526480,130] 472497093475298829870911974414141652386067647,
row (b35[9]!) [813778980,738463769,552188653665,567339454506,584451244039,554187169840,551100252180,288,0,0] 33739425744528255363117225269019898768245860677517526265093,
row (b35[10]!) [738463786,552188653665,558749534244,805486599,554386458649,525600,553918532,584386158612,0,0] 3026947251191395345554090041415703929535657450766833651937048902446767590594,
row (b35[11]!) [872595463,545653842,567206359137,538185770,554352904217,526600,655432,570703940,20,196644] 6199604508327958713083428377864,
row (b35[12]!) [738508807,570568786,541459498,525456,824770072601,163912,558616380436,526596,540992,270404] 479117629532291673111060580256430066633837889,
row (b35[13]!) [872458260,541459538,687513608199,553791585,552176091161,513,557186,532672,276971556,264260] 1416015371820485851198357413823782,
row (b35[14]!) [541459538,738463786,587466892,824801562649,558647885831,538247298,552180220948,285286436,0,0] 479466078717557098921373155463426810534991115,
row (b35[15]!) [872579079,558749534244,552188653665,201369620,687465369625,601568184392,528648,295056,513,0] 1241093638075749642,
row (b35[16]!) [859129843737,688132138,541459538,618760667143,538189844,552238985264,196644,545523809,72,0] 42166310487891883766557915548307096673460,
row (b35[17]!) [893489549337,688132193,541459538,584400961543,551100231728,545554452,69674,264,539131976,0] 6650347655023262762792391109815,
row (b35[18]!) [802913,302133330,704909337,618879035412,558681341959,552180269124,551100284964,541198408,0,0] 30341539775769092184636126705152485139644,
row (b35[19]!) [822227041,738492423,558749534244,554386473002,584386154521,552176001072,133140,270496,513,0] 55828017970604005443299875412658005179,
row (b35[20]!) [872562695,704913490,545653828,552188653665,541360153,551030925332,136388644,266288,540930,0] 6531540449441002152196839601341,
row (b35[21]!) [839004242,738463769,558749519920,554321461345,551165143060,567212670983,36,278658,526408,0] 54833956756638728132503350142300101822,
row (b35[22]!) [549848146,318971911,43028,584386220057,671359073,552238989348,525472,786562,590084,540740] 7983467360759909636410137159074883780420281897960092954,
row (b35[23]!) [822218794,549848146,552205357081,687465399316,584451244039,551102390320,589984,36,130,264] 2236816570073071162591632713579931002207100717417413816
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq35 : b35 = d35.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified35 : d35.all (quick 10 blocks) = true := by
  decide +kernel

private def d36 : Array Row := #[
row (b36[0]!) [839065607,549848146,671187988,552176091161,538066980,553912388,335677488,618760638506,264,0] 1488454656677433874140302191025292669669386350686901434,
row (b36[1]!) [549848146,738492423,824770072601,584386158612,567208452193,552180301892,551114903594,320,0,0] 181710313635560084598704782739664831107188167964,
row (b36[2]!) [872595463,549848146,272826410,539246660,584386220057,553781284,687471690772,294984,136,513] 87453042966772503489501980558664,
row (b36[3]!) [549848146,738492423,552180256865,335587348,824801562649,564341659213860,587468936,264336,0,0] 51826310198254718814241827461902068795328967966,
row (b36[4]!) [839057415,618879035412,688132193,549617746,552238878745,276957232,285347912,68,264328,513] 1765973016130804961786629567529662993358924713140,
row (b36[5]!) [403785764,688132138,872579097,584400961543,552180256816,302063636,549587041,525380,264328,0] 78960667144549034954290508461634360815469010107,
row (b36[6]!) [549848146,893489549337,704913415,567208509482,552046003220,525380,270667824,295056,278600,0] 99643562968588853321701284250116209677953408190,
row (b36[7]!) [659760,554042410,805511175,545525857,570695762,270696473,552238989324,604112916,525380,36] 1335257181932199290838991350275409,
row (b36[8]!) [675547233,587596812,805511175,538185872,335587348,545538084,276987986,552205357081,576,130] 93960719495960602532519140987328654266991648082,
row (b36[9]!) [822288391,675577881,403771434,604246146,584451244044,558616380436,551106463780,526384,160,0] 179154689338715119950385250090171,
row (b36[10]!) [659498,539362324,618794196999,553984130,82,277176484876,824801562649,525504,557316,532516] 7424,
row (b36[11]!) [675547161,587538439,805445729,558647934996,618748067882,539362340,551114901572,167856140,0,0] 11042896752406467925,
row (b36[12]!) [675618864,822247431,403771434,260,538214592,558616380436,618611642393,570509324,526472,144] 816912532136311991,
row (b36[13]!) [612762660,675547161,587530247,552176066657,276987924,285282346,786514,302186508,525456,130] 736516377901121666559795129629957,
row (b36[14]!) [675577881,403771434,822280199,539234401,327692,612632736,584392509460,142690340,48,525456] 179174496379933982084149470627003,
row (b36[15]!) [838930457,688132138,541459538,552188645473,270737428,558681341959,618752247844,525472,12,0] 961718960940573807940046380488405759478645353652,
row (b36[16]!) [541459498,688132193,838996050,327840,277226754073,142655495,612501524,538189892,278540,514] 1295700128207134793553012777780596164322700133564,
row (b36[17]!) [403787818,805455969,557128,604254368,525360,687532445721,567237869575,526608,528520,532612] 6156043018784410865387612919779404883576572731131557913469954093286945410603025761,
row (b36[18]!) [558236714,281167969,687532445721,545456135,525584,589872,570564676,805470288,526624,135240] 34033665031601691570690357610684729870791700668800957435234,
row (b36[19]!) [281167969,584453328921,567339454506,558647820295,525584,786480,655396,514,528584,604143636] 704377992634815226801716786599150264843312625442709091098430946539801082905026140045352233,
row (b36[20]!) [281167969,612762672,687532445721,567237812231,538054698,526416,805502996,541343904,557124,0] 19404452790798959835232632117240952366314777143784176459665441857939801119807020340,
row (b36[21]!) [587341831,281167969,554388586521,618879035412,532548,552188645448,805503012,513,655440,288] 34133408668815585356921917389401448887358920593880947631461,
row (b36[22]!) [621151274,671363169,554388586521,551131619348,584400961543,545394736,805455908,539107396,0,0] 36513540473044215482238196236439704156475822851205983874693541881074,
row (b36[23]!) [549603425,552205422617,824843485191,567339454506,551167361044,655396,570691664,576,272,264] 34213682364974241838625977744150328891470765201852818270305879305463307562
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq36 : b36 = d36.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified36 : d36.all (quick 10 blocks) = true := by
  decide +kernel

private def d37 : Array Row := #[
row (b37[0]!) [549603425,618879035412,552104661017,671399943,538249352,570691656,805441616,567212671044,0,0] 487481175780110900761084897793179087213176167,
row (b37[1]!) [549603425,601572442119,671418393,618879035412,552188649508,805470276,260,302125128,525392,0] 487838550233038502818130566101188058026091881,
row (b37[2]!) [549603425,621151268,570691609,671418388,525584,283669217287,805441578,302129220,526408,160] 34376944067831693813539686055434280064705091653064148083955,
row (b37[3]!) [549603425,822247492,584453328921,618879035412,552176123952,687496839175,525448,270372,72,0] 4100980505501515892937125955513015737370875863008478,
row (b37[4]!) [549603425,738463769,584519327764,567212670983,824772214826,538249264,552188649508,288,68,0] 486352788950172570267977932222357972181623977680987549113682,
row (b37[5]!) [813844577,567237877767,687532445721,541459498,538083348,604246064,514,570560592,278596,12] 624805543314632267008961928054839033616022990226648249928430070578431243565649308418088236,
row (b37[6]!) [554327754849,318971911,604374028,824772214826,539131972,540932,687532445721,557076,520,513] 20321817964105131072743437026685272999204965307559306737556376567164122754880867,
row (b37[7]!) [587532420,554327754849,805376025,545423367,618879035412,655396,526608,538185928,294924,80] 288996090834829502377378412309751155400099520237039264324823987562,
row (b37[8]!) [539362324,612532231,554327754849,687532445721,538198208,587468936,824772214826,68,12,288] 10429287852278315109334901014835361998495932274857909377060065,
row (b37[9]!) [612634770,822218849,687532445721,554454564906,551106449456,294924,570564628,163847,526528,0] 289202833476221592151135013300342683529084259810324569277807756512,
row (b37[10]!) [704972825,612646919,272779361,805376042,553787428,528769,302186516,276959280,525324,526416] 2426000356848165237053804471125907957729156785343907560256525140927884520,
row (b37[11]!) [813844577,620920839,584453328921,526372,541459498,671367240,538116108,302129172,68,266288] 20368427401767626620403036934472016994686168838824400672139079561809840616727797,
row (b37[12]!) [606351520,403787818,805455969,567237812231,584386220057,513,687480053796,532672,541392944,0] 290021267305017773031030515692033561316204341494779812083019191650,
row (b37[13]!) [558236714,671363169,606371865,584451235847,538198148,805455940,558616445008,73776,196644,0] 4138973129976714090308147265252963773556332045534595,
row (b37[14]!) [606471216,281167969,541392938,824776409095,270700569,540740,655432,538116116,532768,557328] 12387958358645492908275727129629761095044781949390207620126050,
row (b37[15]!) [606471188,553848874,570699922,687496839175,554386489369,786480,545538145,525384,270671908,0] 293105534164702463050568980551359188973538618679199097878634116378,
row (b37[16]!) [675577881,281167969,606471216,824776409095,551114965034,544,553721892,545523872,327700,68] 4179895180700268007272116601609147321170853624677661,
row (b37[17]!) [606471188,281167969,805388330,696120295431,277193232409,553943112,570704004,525348,528576,0] 2470928259577090095359548209160329894323167509595590068966830325437824310,
row (b37[18]!) [606388356,281167969,545456135,541459498,538183716,671158297,584451235860,786512,553812040,0] 35138720099242926276117438852440302372073584548127654849893,
row (b37[19]!) [281167969,592257,805441561,587399175,525348,671158314,554321477704,545587220,302129232,272] 198838670986531010688281702476002591743302063475,
row (b37[20]!) [592140,805455969,541459498,584468013063,687465369648,302125081,553844772,167845908,520,513] 2476001796867841746590479492810104594889374950904448625730980518139057394,
row (b37[21]!) [620924899353,281167969,554454564906,822280199,584386224196,532516,640,525384,335708180,48] 35212082222954047531373569724793037964861350243349589687543,
row (b37[22]!) [281167969,606471188,805441561,721839792135,525380,541147178,528,532768,335683632,270729252] 4197433195469951120880636021749549369069932097576179,
row (b37[23]!) [606471188,859136147463,281167969,567271362602,554321477657,285409316,525360,68,655432,520] 35112542012214421693135918284455824715156083217750460728566
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq37 : b37 = d37.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified37 : d37.all (quick 10 blocks) = true := by
  decide +kernel

private def d38 : Array Row := #[
row (b38[0]!) [606347428,403787818,558618527841,824835096583,525570,540960,541392921,671367180,557128,136] 189723949003916452075698334136740265183232028711321667552189668644115142012,
row (b38[1]!) [606375961,545653844,824786912268,671358983,538058800,557314,554336190506,553812040,327812,0] 9140572163158539342656816879261836520206223674679823871594791605530,
row (b38[2]!) [809640033,403787818,558631124999,620924899353,570753036,567212703780,538069064,655408,258,0] 4217894227839671436458211586902301262223096243223837,
row (b38[3]!) [403787818,551173638180,620895567897,570703879,545523844,805445729,288,541261872,528,655372] 163279499782522962844582215527043652919936552742733083776214574329116227306715670166813916,
row (b38[4]!) [679743585,554042410,620924899353,276973604,824835096583,525472,570689620,541343816,327692,0] 297039315481097299750463560570418426926335654307069141736031786397,
row (b38[5]!) [813844577,403787818,554352967705,620908126244,553811975,335593484,557316,640,525444,264264] 35433497675297728153801362800390829476393665921713141208311,
row (b38[6]!) [403787818,704921607,567206315020,620924899353,824786886692,541335600,545525952,513,327816,0] 9140777851350600686885850585894635045854534742060779565000696222980,
row (b38[7]!) [839000148,606471180,554327754849,335581209,551102382122,567103528967,258,532752,640,135216] 4221079081198925922094734040288299763224681971348821,
row (b38[8]!) [558236714,606375961,824786912268,558631157767,258,557376,671359056,139332,138485808,525472] 35504872898836002523823414904421140457641486076216822748445,
row (b38[9]!) [671420458,557981793,606471216,558513602567,270482,302125081,551100284964,278600,768,557068] 4250047267306482733065696780707031052164154853221724,
row (b38[10]!) [558236714,620924899353,671416327,558618527841,551100293156,278596,570695760,805355532,160,0] 35677003253610291426545242106666613104070879343924390090109,
row (b38[11]!) [558236714,824786912268,620895567897,687538749447,584386224196,302125136,532752,196644,513,0] 4261739282147375807044071457436271537591967000214750,
row (b38[12]!) [558112865,403771434,679755783,620895567897,538214546,824835096588,557314,327716,135248,72] 300105958666581957463611050156379112594213383566063946906409653452,
row (b38[13]!) [813844577,558236744,620924899353,285409316,687530360839,266320,270696460,570564676,42,513] 300311647594444599500247460755453734782703517513119684512748420327,
row (b38[14]!) [544810,592257,805455969,584468013063,277193232409,538189860,545554564,687467470896,12,192] 2520922126112480604446521507982727950624311312444406265036804681157536995,
row (b38[15]!) [403771434,571501322337,606371865,721831411719,551102335048,786444,545587332,285409316,48,0] 2519320958008107742262280530761033234111676140541768775193024006914594078,
row (b38[16]!) [621026525196,839057433,558618527841,335679530,270696516,544904,687480053767,276906020,513,0] 300098929465074976958311559680323850569686129617276333640850101535,
row (b38[17]!) [809650273,621026525196,285413418,558647820295,671352857,570695700,538083400,553975944,36,0] 142510486293625477415867242884380587019768771872,
row (b38[18]!) [606343193,687538749447,541459498,824786912268,545538244,570564628,538214480,540832,36,258] 206050268826365047251441177639161214924426345932295442684881231133800303803549295010985237,
row (b38[19]!) [813844577,554454564906,606371860,570703879,270733360,671354905,139300,567271391244,525384,0] 136379859427577417353928063304787654987958691440636257711396,
row (b38[20]!) [805507114,606471180,687513608199,554327754849,570689561,558618542160,540992,538058788,20,0] 35921699751327733629388034925826917702779125935400105805196,
row (b38[21]!) [805507114,621026525196,554327754849,545603591,671125529,540744,584386224148,538185888,288,0] 5593828989517421481923368265449210325249933131328191415478820445298949752303461582,
row (b38[22]!) [841981435911,403744788,606371865,558618527841,687530360844,550972244004,570695876,516,258,0] 12677258693205432768288343685898816171121323038145905897,
row (b38[23]!) [659481,403783722,570757266,824801566727,606371976,553918561,551030931468,532500,278564,258] 1939467995046128456897203090084019009681966369
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq38 : b38 = d38.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified38 : d38.all (quick 10 blocks) = true := by
  decide +kernel

private def d39 : Array Row := #[
row (b39[0]!) [339902489,606471188,805455969,696086773767,551114903594,570689548,553918500,541138992,192,0] 4305584336535040454751896877418875021786795380655398,
row (b39[1]!) [813844577,554454564906,620924899353,278535,551169433648,270606356,163852,540708,557248,640] 303389938751356936406172819862769492310702457692758353313754334501,
row (b39[2]!) [606471180,553979946,554327754849,671399943,584386220057,824776409124,513,532672,167845908,0] 105612403252389641037231410551647268996407157943628474282411980649783,
row (b39[3]!) [331818,606471188,587472903,824786912268,671383577,545423440,272,270667848,528520,538116132] 513655098744935138535308303312694386542933293,
row (b39[4]!) [841981435911,570757256,621026525196,554327754849,550968049706,545554624,671125529,264212,0,0] 36191418995750163803679185551248766867519481160268784893178,
row (b39[5]!) [704974873,606471188,558647934983,824786912268,538198058,567206350920,541335600,142688292,0,0] 4314353347363372767208770278709142142528581739295976,
row (b39[6]!) [545591442,606212121,554454564906,839000071,270606384,687480079372,567212703780,160,525332,0] 4305585763044834378562604659106368638981725971629263,
row (b39[7]!) [809650273,558749532196,567237877767,570560537,687530354708,163852,276893744,592144,258,513] 105338963973328619045558224663686960824602201405,
row (b39[8]!) [809650273,606240793,671424532,558749519920,550968049706,584400961548,553943047,270671908,0,0] 36265870718622972718184098357702533755150890906146478023998,
row (b39[9]!) [809650273,606388236,335683591,567339454506,584386281497,671358996,163912,545394768,36,513] 40360047779823927018762036026451630707487500448513934032393518,
row (b39[10]!) [809650273,621026525196,551182012458,167841817,655432,558647934983,553787428,570695700,258,0] 36289510703717765053822899655079634282302977551907026687221,
row (b39[11]!) [606388356,805511175,558618527841,554454564906,687465369625,525576,570753044,553811980,36,0] 299309759561661768338220530020121206202054529702595596475843449015566243172,
row (b39[12]!) [822288391,606471204,558618527841,687530354708,584386154521,551131627532,541335712,48,132,0] 82819124755857022544800463174832544607456440987920434802062716337383,
row (b39[13]!) [606471204,587538439,824786912268,671158297,551114903594,545525920,528520,196628,294992,258] 304049030338756416571548407620785012038124752898288332518372482420,
row (b39[14]!) [822247431,554454564906,558618527841,620924899353,671424548,258,570621964,139284,537989168,0] 2555646094962989486147030547970022833270078876083975908166449660523740409,
row (b39[15]!) [704978951,805441561,606471188,558618527841,551114838058,540708,541360208,270671920,196620,0] 2555371889111897002607890453540686064625130956201499383472307821800332518,
row (b39[16]!) [153191436,671424519,606471188,838995993,551114838058,567206354980,541229136,532672,48,260] 257238847949575795467080323190227728997811861543001321761937298318534,
row (b39[17]!) [813830241,606388236,554454564906,570574916,655396,567271391239,272826393,73748,525448,258] 2840009958006085552537072477489075336055884150460103446898484382277867689167,
row (b39[18]!) [813830241,671432711,567339454506,606113817,551102349384,541261872,570574860,294932,264328,0] 21450494143779574369551049259810895735344550755255081600968747190840019903108340,
row (b39[19]!) [704987143,532865,824786912268,620924899353,551102382122,553918500,270671940,528456,20,48] 2557097325926126831099624162345370861458375833829587284138540794267186412,
row (b39[20]!) [838995993,621026525196,541409322,558618527841,671162375,270671892,551106576420,553812036,0,0] 9622760990106703558482850057549204026215302361657288131275725984883852498,
row (b39[21]!) [704970777,539362388,805455969,538116132,618777419783,553922626,528426,532528,285347912,258] 4334829333737922933113752172104537305931998848378213,
row (b39[22]!) [539242593,558236714,704970777,558647820295,525504,604244104,805455944,285280292,68,135216] 36387925470241771447554699539995424990779782046673201681815,
row (b39[23]!) [738492423,281167969,558236744,320,824776394788,570689616,551114838058,539131929,545394736,0] 657137685627710742673606099980153832837
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq39 : b39 = d39.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified39 : d39.all (quick 10 blocks) = true := by
  decide +kernel

private def d40 : Array Row := #[
row (b40[0]!) [671432711,281167969,567339454506,604147737,525570,539263112,786498,541138992,545456148,544] 123297245340041831775886276503080291450113735962668247386376563256617,
row (b40[1]!) [621151274,281167969,824805754905,655432,545456135,551131684932,528642,570753044,526608,48] 4570094136695554160616787654355383510375,
row (b40[2]!) [822157319,281167969,687465369625,604374058,538247332,539263056,544,545456148,554193455152,0] 800348970757537549171581033680351256200592840896714085,
row (b40[3]!) [588681248793,281167969,671158314,558698233863,526472,604374064,805373972,567237808200,513,0] 367968219472883409149626890869929302222008952204,
row (b40[4]!) [635957288967,574816281,281167969,285282346,786564,558749517844,526656,160,655618,537993264] 43865271832602832315997750554211064948113,
row (b40[5]!) [281167969,574687257,822280234,687530360839,539362376,604244104,551131680848,532548,163860,0] 4343757459030706682550198969614719356930956523115904,
row (b40[6]!) [738476074,281167969,575013968,824801560601,567237812231,525444,532528,526656,270606356,68] 61731254207072291870613777204488869250,
row (b40[7]!) [872579079,574816281,281167969,552188649540,558749517844,550968049706,553943112,671352880,0,0] 280963751051175770034077801026945,
row (b40[8]!) [621151274,281167969,545523908,687496824852,805470233,525448,584400838663,526372,516,327728] 4346509225690612447695088259252506997587721836377396,
row (b40[9]!) [822247431,604254354,570626073,554454564906,671416368,545554498,513,539107425,73764,264212] 53305770820123997563684841367038190418125497652,
row (b40[10]!) [608568362,281167969,822247431,671162404,584451231769,264212,67632,539107408,545554624,513] 61811582953001030693290608541480021302,
row (b40[11]!) [608568362,721839792135,281167969,532672,552238977049,553787458,786512,525360,294932,264228] 518492726088157195857251899228753388445787382,
row (b40[12]!) [545409121,554042404,608337945,859136147463,538183872,687475853360,552188645448,335587348,0,0] 2356931896733874499453878737082891222259,
row (b40[13]!) [281167969,604374058,822157319,691791792153,564326633115696,539050020,557248,545587360,20,0] 654852486874582510275757489014535179562,
row (b40[14]!) [675610649,545409121,838942727,618879035412,525472,553922752,552188649540,264240,73764,66] 46253609313988369821045022686863756240650223021540612,
row (b40[15]!) [893495853063,675577936,281167969,567339454506,584386281492,67609,539246664,520,525472,36] 78347628937453641382510660887893,
row (b40[16]!) [872458260,704917584,541214817,567339452452,558631157767,552205422617,525360,264264,139332,0] 61655458496788918956969216888113493249,
row (b40[17]!) [549603425,539312292,567339454506,805380103,584388378649,302057492,604244104,655624,525360,0] 4569844906449295516365109900767674244396,
row (b40[18]!) [621151274,549603425,552239009817,570703944,277020679,272769090,671383620,786452,264240,513] 1093828789316244200871869049962669364784779160223034749,
row (b40[19]!) [822153258,549848130,335712281,604250258,671354952,139361,570507271,538116144,539262996,258] 978891907616500094985551660404807623876211158405,
row (b40[20]!) [852114,549848144,567208509482,552046003220,687496826905,570703879,551106547778,264240,72,0] 4662127426778737899513214681834910,
row (b40[21]!) [549603425,671387714,567339454506,352485383,132,786624,604119060,570689561,539238448,525384] 460742107092087623196110273391870551091641949397,
row (b40[22]!) [621151274,549718113,306380825,824801566727,584392525892,335683604,671367234,526468,48,513] 54924657301452157567659874182740825971927,
row (b40[23]!) [822218794,549603425,552209678361,570819652,604244128,343740039175,671359056,525378,72,20] 4355354607546446696936430729319638258343432536763782
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq40 : b40 = d40.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified40 : d40.all (quick 10 blocks) = true := by
  decide +kernel

private def d41 : Array Row := #[
row (b41[0]!) [738496537,549603425,554042410,539246728,551165235248,824801574919,557128,276891668,264260,0] 519244148851197901170059636701162901619285408,
row (b41[1]!) [851975,549732449,299154,567339454506,671359056,584386281497,539107348,66,138485808,525472] 2795506689381012532621491174579615,
row (b41[2]!) [549781650,805507097,687513608199,538185770,552180220948,604374052,557314,553812034,139344,0] 519538073644632800209832066089971706910352683,
row (b41[3]!) [549848130,285413418,604274695,587468936,687465399316,551106461732,552239005721,805455944,0,0] 4361162780184642880268821976342811669132329070128335,
row (b41[4]!) [549603425,618879035412,570769415,552205488153,513,805445680,671359012,540930,272793672,66] 520234971974892803363514874139089569245828394,
row (b41[5]!) [621151274,549748882,584386285593,640,805470215,552176066657,538247188,276891696,285286436,0] 36632801586663099577603566318002145520485299369204680312116,
row (b41[6]!) [822284330,549848112,618745987097,276973665,570499079,538058772,539263056,671416356,260,66] 16990316884586144371005275163057963205942,
row (b41[7]!) [839061529,549781650,403783722,551106543682,553912392,552176066657,604258311,655408,20,36] 520583249978497525044870888121659645875012855,
row (b41[8]!) [893495853063,549848144,285413418,272779361,584386158612,567212671042,539263001,640,525348,0] 43357257234398832320422357336631539742037,
row (b41[9]!) [536673,570757266,567212670983,552222199880,687264010265,618879035412,805445712,538183872,0,0] 3359827607968221112852040507551918144776154316,
row (b41[10]!) [552243200025,573825,549718113,687496839175,551114903594,618752264228,786624,139284,72,66] 47749824077808313027420146216141,
row (b41[11]!) [621151274,549603425,584400961543,552243200025,513,655648,786452,264264,276959280,142673956] 521628768755474994736491898471424677325653302,
row (b41[12]!) [822218849,563044485168,671420458,604274834,584392458247,514,564326658285588,201363481,136,0] 62266031345289630306912158339490202973,
row (b41[13]!) [538251410,536624,721831411719,618879035412,805343257,567206350920,552188649569,294978,192,0] 521977217940740410290326137423696014587540726,
row (b41[14]!) [549603425,554042410,552243200025,839057415,551100227664,687471659028,604114992,278600,36,0] 62307569715206148180503211589260131550,
row (b41[15]!) [738240532,570757266,549848112,551106543696,139300,567206350945,302057497,805380103,272,514] 522673777856633172108754734860528440641144150,
row (b41[16]!) [738508807,549781650,768,557441,552180285508,567206289444,550968049706,272697369,142705684,0] 400730140167657690864947754727397961067,
row (b41[17]!) [536673,852114,687465336857,584392572935,539234376,567339454506,551148458050,163860,139344,0] 2785271029964675885932726590680429,
row (b41[18]!) [403771434,738463769,549603425,587473028,564358845368340,824801566727,526656,278564,264272,0] 236644098537270393003209922222449777474776243141195745136009,
row (b41[19]!) [872554503,549603425,587596866,687480049706,552180203556,513,272826393,258,302125128,163860] 27879186583159248363869917615644708638090,
row (b41[20]!) [549718113,704909337,344106,554042404,590112,824835096583,276973636,539041812,525448,135234] 400803806487389134134607468819248198899,
row (b41[21]!) [549603425,839057415,671432746,552176091208,276891696,618745958425,554042436,538058772,36,0] 62349128070536627651553749830314759390,
row (b41[22]!) [549603425,567339454506,738492423,539234329,564326628925488,786468,570769544,276987970,20,0] 62349148462229563551466666640464418130,
row (b41[23]!) [536961,621023274,721839792135,805455969,552238878745,538189890,270671940,294932,196656,132] 1985304447572170788341375449036806387942319078149353885224407452914
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq41 : b41 = d41.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified41 : d41.all (quick 10 blocks) = true := by
  decide +kernel

private def d42 : Array Row := #[
row (b42[0]!) [839057415,549603425,621151274,671354952,552238977049,551114907716,283635681300,264228,48,0] 381367160770028895678307049540583523266539172764370167,
row (b42[1]!) [549603425,721831411719,618879035412,266432,327812,822222916,270606384,538214466,539004953,0] 135620106766243487160699765970200971473327785124094187719940,
row (b42[2]!) [563044485168,822218849,738463786,570695687,552238878745,525570,302139460,167845908,136,80] 45464947437482884722702805766500722697898100054,
row (b42[3]!) [893495853063,549603425,721827203097,567339454506,552188583972,538116116,302125136,264,258,0] 195996046263136334682660932485753958297250352385,
row (b42[4]!) [738463769,549603425,554042404,135240,859136147463,283635681300,285282346,539295792,258,513] 4387473381608604659869994244076695338126462291057923,
row (b42[5]!) [822222945,687538749447,584519321612,618745991193,538069060,539234496,541147178,520,294932,0] 11375420414159759616924069626466598432140,
row (b42[6]!) [598401,822280199,552239009817,554327754849,272711722,264260,538214466,671137804,570564628,0] 98708090967353364970515858,
row (b42[7]!) [621023274,813844548,552239009817,584400961543,294932,541459504,687465399308,538058818,72,0] 6946005939927145157210258501981958061294,
row (b42[8]!) [612667538,675547233,567339454506,805373977,584400904199,539164720,538247188,270416,12,160] 62436626084206954486498422480594861455,
row (b42[9]!) [813844577,618879035412,552209678361,553975815,675547216,551114932290,570564676,72,12,48] 4396198858288883239726869475160847446927201764654331,
row (b42[10]!) [675350553,824786912268,584468013063,618879035412,545558720,72,552180285508,525570,528,48] 321637064781173894645690096986212697528358788407,
row (b42[11]!) [621027335,675610666,805455944,552209678361,558749517872,270631948,584400904260,525332,160,0] 62478164349387064794920173680810022221,
row (b42[12]!) [276973665,618879035412,306251801,822280199,584386224208,552239005708,659528,545329200,513,0] 523719293563655042331667421437074686057241943,
row (b42[13]!) [893495853063,675561569,552209678361,567339454506,570574920,551100170252,283635681300,520,0,0] 396188273057368139015511341,
row (b42[14]!) [612667538,822218849,539037721,554454564906,20,343740039175,163852,570695872,655426,525570] 9504146330804268974354107700103627189652,
row (b42[15]!) [621151274,679804935,824786912268,306251801,584386281492,538083396,516,552188645448,48,264] 595444388104886350190234596218070,
row (b42[16]!) [541214817,306251801,841981435911,618879035412,679741508,552238891020,584392511568,513,192,0] 24786233171446348631454686073383785594108269787,
row (b42[17]!) [872464391,552209678361,679576596,567339454506,538069064,584392511568,528642,292225615884,0,0] 3323462966864817869822452020827365,
row (b42[18]!) [620892202,813844548,552209678361,687270313991,551165263884,554336133217,584519321620,258,0,0] 24778915571194995511379050331917233922288663789,
row (b42[19]!) [738496537,813844577,554454564906,553975815,526608,270696516,584258226196,550968041520,12,0] 14074209766624182013913027319756638248310422781,
row (b42[20]!) [738496537,822157319,554327754849,558749517844,538054698,167854092,526404,570753160,264240,0] 61918136963628630014540150927450461530,
row (b42[21]!) [824786912268,554042410,588681248793,612646919,538251400,640,552205422672,276987924,67632,0] 888395874494748935015727,
row (b42[22]!) [553979946,588681248793,824786912268,696086773767,552307073044,283606321200,278688,576,513,0] 7462373541654461338309363819961,
row (b42[23]!) [813844577,671420441,575013960,309380333575,551030925332,553715724,270667824,589984,526608,0] 62681415143518987469002431289566987578
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq42 : b42 = d42.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified42 : d42.all (quick 10 blocks) = true := by
  decide +kernel

private def d43 : Array Row := #[
row (b43[0]!) [545409121,621151274,588681248793,671358983,538054722,539299976,768,294932,285376584,49164] 62640464760427466197984707338706412895,
row (b43[1]!) [822280234,545409121,574687257,671358983,552243175472,564326658293772,604374036,302125128,0,0] 62722953513404162963959107781591885129,
row (b43[2]!) [554042410,561177,824786912268,756191117319,538251400,539246664,545554498,264272,163860,132] 7477158728048536815133180355810,
row (b43[3]!) [574947474,612762644,822280199,687465399308,539238532,537989162,167839769,302129232,260,48] 62515311815256858608353686174033816981,
row (b43[4]!) [621151274,574947474,679755783,302059545,552180220948,824772200496,266400,551100284940,72,0] 52411912352098013063712686152974475275177835472895892659573973,
row (b43[5]!) [822182924,574769224,679804935,618879035412,552205357081,538054722,270729264,272793680,264,0] 159587674834952224263719607364967382255844295916590299,
row (b43[6]!) [872464391,588681248793,679743585,567339454506,302063636,276959312,539131916,525458,272,66] 10354769302400141015423889311769043342565,
row (b43[7]!) [575013954,635957288967,813844577,671352857,526356,551102382122,138485808,327692,278596,160] 4407919398583746227848062957531830148598275307361518,
row (b43[8]!) [574947474,738463769,567339454506,813830241,292225615884,309380333575,264212,525360,526408,0] 477279667225691693278934436889057576851522067175062783,
row (b43[9]!) [738463786,574687257,822222855,558647887940,552307073044,551100252172,276959329,80,327728,0] 11228076821039445415221752557108032851310302555,
row (b43[10]!) [552243200025,612762660,601572442119,270631956,551114903594,554352910416,805455884,655426,0,0] 5704619393814383906999562,
row (b43[11]!) [276973665,554454564906,612532231,584254031897,822222884,538251312,655372,552205484052,258,0] 62764532443188128581968255622200771918,
row (b43[12]!) [704974873,612663442,552180256865,805388295,567339452452,285409322,270671892,48,525324,516] 62764532299591915591324291839371064557,
row (b43[13]!) [541214817,554042410,627350601735,859131938841,538189860,640,552243175472,192,270614540,20] 48041982765155502465137225612502,
row (b43[14]!) [539299865,618879035412,601572442119,679755873,538001420,805441602,541360274,264228,72,160] 151417290582610216154,
row (b43[15]!) [538251306,635932147719,679755873,554454550576,824786886692,552205484044,584386220057,20,0,0] 62806070664551842946412411105015643430,
row (b43[16]!) [539299865,838942727,696055333908,554454550576,550982721572,618760638506,553844748,264,160,0] 7487062227104390224390878479589,
row (b43[17]!) [621151274,813844516,584254031897,12,552243175472,671162375,541329505,302186516,278688,513] 4422507334520069025203636142907740723175102435378494,
row (b43[18]!) [704974873,813844577,618879035412,552188583972,567237812231,541329456,81932,135234,525504,0] 527203615728163916371801386134698426252735741,
row (b43[19]!) [570757145,738492423,813844577,403744788,541329456,272,567078357028,526416,135240,538083340] 3381350553408661388823706545591022029769885018,
row (b43[20]!) [839010316,738234393,403744788,135240,552243175472,558513602567,541329505,553918530,525584,0] 47992460328633802280315476067547,
row (b43[21]!) [608568362,679755783,587468992,824786912268,552239005721,538183760,302063636,276891684,132,0] 9498024840874797387665442224034008085017682956384535764,
row (b43[22]!) [608568362,822218849,584392458247,201363481,551131695116,696057399344,163860,320,264264,514] 55437158571355789739840813359517638657291,
row (b43[23]!) [608438297,839010316,696120295431,567212642401,552307081252,551102382122,278594,73748,160,0] 40482137356292507872123839134798307466198498559
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq43 : b43 = d43.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified43 : d43.all (quick 10 blocks) = true := by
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

private def d45 : Array Row := #[
row (b45[0]!) [805457962,556139588,574947353,756191117319,558618511457,551100252240,302129218,278600,12,0] 4437209400808189026336938574077747167739414960997662,
row (b45[1]!) [893495853063,556139592,276975713,588681248793,525378,655428,272711722,302123020,545538208,0] 65482319491028428152106995037158154241311,
row (b45[2]!) [569355935841,608568362,833425031175,285280268,270684232,343733735449,163920,655648,544,513] 529305028571249854184365277452162545021635864,
row (b45[3]!) [608568362,558616432737,721827203097,525504,556073096,283604238372,302063623,278540,768,48] 37246530211794642688867061584016682488509615778400258247957,
row (b45[4]!) [623040954393,335695914,556015713,839057415,558749517872,278564,272762952,655440,136,525324] 91872808913564439495939171305904314602279423255,
row (b45[5]!) [276975713,829096527897,543105,612663303,687480049706,570689616,196656,551165239332,130,12] 7527135697825193598898015464886,
row (b45[6]!) [551165251626,790625,721839792135,302057497,618745962544,569360187428,545653840,133188,12,0] 4443055407705961940811729028985593810599260205417763,
row (b45[7]!) [335695914,556015713,809664537,309380333575,558749519920,738461732,584400898120,67596,513,0] 16526801600854647094576019071370530,
row (b45[8]!) [872548364,554454564906,569355935841,721825107993,551131697224,558631157767,276891696,36,0,0] 343780718028153346092567299493120840926545118504,
row (b45[9]!) [756191117319,839012424,403771434,569355935841,541392921,564341690664972,532516,80,258,130] 527911232785672491127942932661970519518676263,
row (b45[10]!) [272842794,556139588,679755873,588746197017,604250119,277193236500,302057484,786480,132,513] 4595943465028109641793232880630040910769969212399559893,
row (b45[11]!) [679821319,561537,569360126049,302186521,550980620330,805355532,167839764,604246146,264264,0] 78410122925999283131281031931276061512942,
row (b45[12]!) [556139592,872550442,696055333908,574816281,309388707852,283635695623,538198146,266288,68,0] 659133795760007074175542973197530668292970608667934852075283800069374,
row (b45[13]!) [872548377,575013960,558647951367,569360126049,538185770,277168066608,671367180,167839764,0,0] 65312286036596191439607917642148168803658,
row (b45[14]!) [556015812,809648225,403783722,696120295431,618745987097,309374033940,584400832524,36,513,0] 28391314587297553800892199414134239999328,
row (b45[15]!) [839061529,696055333908,569486942244,604028935,551165247530,528450,272762960,163852,264,272] 238158381940323514026965289231747022254589953279,
row (b45[16]!) [872562695,285413418,696055333908,569486942244,554352904217,160,525360,557316,81932,270402] 136831801497829990534234956736963809007745709403,
row (b45[17]!) [270733337,813794324,704724999,569486942244,551165233200,554336133186,618748067882,288,12,0] 16055537965530099777745337145283150505189,
row (b45[18]!) [556139556,679772167,551102398506,623040954393,278660,283604255764,570753036,805380144,66,0] 38603761214127308905130040450422099279659788955890162830816567,
row (b45[19]!) [679821348,608568362,786529,283669217287,279340714009,569385291848,570689556,538052620,144,0] 4445912763162963908122645621845359515548583930893624,
row (b45[20]!) [608568368,839057433,569360126049,679755783,551100162068,151062564,272711722,327692,130,160] 2625046075917137502910986505874420331644890204471293954349040064086260990,
row (b45[21]!) [608568362,704909337,551100301324,569360126049,309374033940,335683632,545538055,786468,66,0] 187947633389883675630743603853063290880215997847747472706754,
row (b45[22]!) [608337945,839073799,556139532,687530354708,558631096417,538189954,272769090,73764,258,48] 4601928533991546639912130962128490859106842187621842153,
row (b45[23]!) [813907975,675547233,556139556,302059545,551165143060,618748059696,570558536,167839756,272,0] 279553787342658484934021972718338476803700237646
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq45 : b45 = d45.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified45 : d45.all (quick 10 blocks) = true := by
  decide +kernel

private def d46 : Array Row := #[
row (b46[0]!) [675627050,555884641,813842439,570819652,604016665,564358839083028,196656,272793666,264204,0] 38343093994278470349009047043777572169037,
row (b46[1]!) [839073804,675610649,556015713,618879035412,558618511408,538183816,167845895,68,285280292,0] 124163521252185908446202744912704639717974415562249466,
row (b46[2]!) [675627050,569486942244,839057415,604112908,270402,277168096276,167841817,144,545525808,513] 1123059125506256249821903792758334268272724460767,
row (b46[3]!) [839057433,673468513,608568362,567103528967,538189904,558616416304,335691788,139282,67620,0] 2769998901383375836883032435266717711479700046227752170,
row (b46[4]!) [673468488,620896263,838930457,541335649,558616428580,551165235242,18444,160,403769392,192] 11587115734733417009815313781591790047748241951924660069600576,
row (b46[5]!) [538316882,838993945,688130124,554336125994,558681456647,539238436,589872,139361,196628,257] 1567920,
row (b46[6]!) [738480170,539394073,567206359137,554386457648,570688642,824784789511,551106463780,532548,0,0] 142555594890006339344443600551004375262421,
row (b46[7]!) [872558640,552339574809,671371306,264321,269568036,553918471,545392737,570572872,513,528576] 8607203984969294599242272357176768,
row (b46[8]!) [704913490,872464391,558635288673,538214540,565425079394340,567338405930,554321510425,129,0,0] 543732794636,
row (b46[9]!) [839004242,756191117319,558635288673,551100235812,541458457,552172945476,567271359530,72,0,0] 38262384222631260321723630,
row (b46[10]!) [917511,545591472,567206359137,554352967705,618744817684,552188583972,584392508498,525442,0,0] 16951626009080384857,
row (b46[11]!) [939597831,587534465,538183820,554327769170,604016665,269527060,532610,539115617,278720,288] 300221,
row (b46[12]!) [704974873,604389383,551131689042,558482162708,552180253744,553844778,264228,786504,528641,0] 98829265338566280183393700712150840710322,
row (b46[13]!) [688130145,839004242,552306024468,618760667143,339871769,270465,538116132,541328426,520,48] 177247537243237202399276216,
row (b46[14]!) [809633889,554106887,604291212,671351850,584392508498,539004953,520,538183752,147524,163860] 9225145128966917887822988493571331,
row (b46[15]!) [809648225,738508807,538062930,393258,270465,263298,552239005721,553912356,532548,570499092] 4563976021367745726,
row (b46[16]!) [790553,539377761,704913415,269627474,618745955364,538247210,295042,69680,540744,545456148] 51401415667894523059,
row (b46[17]!) [809664537,551249055786,756191117319,567206359137,558647870546,269617172,557376,539041828,0,0] 160208453032844530949,
row (b46[18]!) [893488506900,541474913,704913415,551131689042,201363481,539234352,553912392,558615365700,0,0] 89169253226855077047,
row (b46[19]!) [839004242,738463769,541474913,567205236778,20,49159,335677476,538083400,532738,539238529] 2357082830362209682770068667,
row (b46[20]!) [738460714,545685588,553922657,584386220057,551165249572,824709267463,541343873,514,139330,0] 60802503509019357410529155293688488199564,
row (b46[21]!) [852010,704906324,281167969,554321510425,551232282660,558484228144,285351943,514,540960,129] 104364848222733714,
row (b46[22]!) [721164,805455969,558782038023,570753049,538183716,539231304,292193112106,557981762,48,132] 136279858251129060409232845,
row (b46[23]!) [558301226,786529,721839792135,618745958425,552184448080,558615382052,538214466,142676016,0,0] 16081202885774599099365220535823783
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq46 : b46 = d46.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified46 : d46.all (quick 10 blocks) = true := by
  decide +kernel

private def d47 : Array Row := #[
row (b47[0]!) [872550425,281167969,571532779586,285409322,704906320,558748450823,539100228,258,36,525384] 876051254375892411682274,
row (b47[1]!) [671432711,805507097,281167969,551265837076,528426,540708,604119088,526593,532546,570689665] 707582265919989555449816143014812351777617326294226561848203564557574,
row (b47[2]!) [704987143,281167969,805507114,604016665,554041416,545391682,552172920852,541329456,525600,0] 80447158599119658490037372082083846544037696794,
row (b47[3]!) [962141917209,281167969,567205367850,570769415,541204528,552071143444,525600,576,545523841,0] 172409356733418805103683827229612672140625,
row (b47[4]!) [281167969,805507097,621020202,704921607,551100162084,558681424916,554352910402,539361328,0,0] 9590090161367807102946106980136764714247,
row (b47[5]!) [839061529,621150250,281167969,558681456647,687465373716,564341665499172,539231280,528513,0,0] 1224362315024735793172042382830877,
row (b47[6]!) [962148220935,621031584,584386285593,541392938,558631028772,552046003220,538214546,257,129,0] 512264940906528888932091221,
row (b47[7]!) [539242593,822280199,608567321,335676458,263240,551131684944,704907284,558484228144,149540,0] 7536579837554309333634165796188,
row (b47[8]!) [822215722,281167969,570884103,608337945,538058772,552172855344,640,532560,302125122,264228] 7536724916302009823251791899990,
row (b47[9]!) [281167969,623040954393,859136147463,671131668,545538177,526408,553783362,538378288,263204,0] 145956542318999258616366418,
row (b47[10]!) [917601,553984007,545525906,590081,538214466,554336190506,584386224212,539136025,48,132108] 433667579783680292562033963,
row (b47[11]!) [917601,612667538,551100227668,539164697,567205302314,554386457648,276987911,66,557328,12] 75178379443218584893,
row (b47[12]!) [738496537,554049543,824786912268,551100223560,552172945492,554386457642,66,532752,544,48] 174627548362632510162487594691301831560503,
row (b47[13]!) [872579097,401415,551135889480,687464337450,552188645473,570689728,532546,553780236,516,48] 19640851256887304521801139807049151,
row (b47[14]!) [679776322,852114,554041441,276873223,538198058,270667801,263360,539100244,541229128,557068] 20369285098957,
row (b47[15]!) [738496537,813844577,402739242,584451235847,538183812,539231280,541343873,567103522828,72,0] 380456275781895129453186360,
row (b47[16]!) [839010376,604377113,679804935,554336157762,538005546,553747468,539231424,264321,270372,48] 40457181508045751602,
row (b47[17]!) [813844577,604377130,704906324,554352838681,343740039175,551114842148,12,528,526465,264384] 434885762837620709676531093,
row (b47[18]!) [813858900,539365473,738476074,567271366663,302057497,277160730672,584385185804,525348,516,0] 329708118961972961598158293,
row (b47[19]!) [893495853063,538316842,704913492,554352838681,12,558615382052,72,539246689,192,553912449] 52851368109275389374,
row (b47[20]!) [839000148,545656929,738476074,552239005721,73735,538189890,269633548,554321445936,540708,0] 52851182223431400749,
row (b47[21]!) [809650273,545685588,738460714,552238977049,584400838663,553918530,135315468,538183816,36,0] 329691125764143376606612810,
row (b47[22]!) [738492423,575012889,805455969,538202154,539304065,269623364,558616416336,553812034,48,12] 6457254466165672722627290804174142,
row (b47[23]!) [939606023,574955666,545542241,618745958425,567071019050,302186508,538083394,269623344,514,0] 2344992021494008003261418790
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq47 : b47 = d47.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified47 : d47.all (quick 10 blocks) = true := by
  decide +kernel

private def d48 : Array Row := #[
row (b48[0]!) [575078425,153191436,604114986,538202184,567237812292,671351874,833391509511,270664752,514,0] 230505801075864822877858654700853,
row (b48[1]!) [551173638180,541491225,671371361,553848874,570507271,558616413232,786444,589960,514,263234] 83245584799680607300941745736213734799801827741134770442286537,
row (b48[2]!) [704978951,545409121,805507097,604262442,540738,80,541329456,538312716,552172920868,295041] 16650998632256558091201520830340424054046,
row (b48[3]!) [839061529,541401234,552192843873,618877992967,671351850,264228,553780290,538083340,532560,0] 44809771349890335727878811178773841677633,
row (b48[4]!) [939606023,541401234,584386285593,618764829738,551131613196,545522848,539107425,540708,48,0] 20562996895226241712233236190426436,
row (b48[5]!) [839061529,289539114,402720816,671359073,567271366663,627334858788,541329568,514,525392,12] 27475488222908989640852795,
row (b48[6]!) [962141917209,612651168,567205367850,554327754849,584451235847,552205419532,525570,48,80,0] 12788196468571194691,
row (b48[7]!) [813844577,704925762,567205367850,302129159,343732699148,618877980697,516,538183752,526416,0] 841095433443891832193248583,
row (b48[8]!) [872554503,704925768,567205367850,554327754849,69255180,552305987609,532738,513,129,294992] 77208065162006541578,
row (b48[9]!) [539250785,839057433,608444562,335679530,269647938,135348236,567338409991,679741476,525360,0] 10676084046989417172786543572860334,
row (b48[10]!) [608600089,813844577,570708160,567271366663,550968049706,703963462680588,526372,264321,72,0] 230514764019551427667392667667743,
row (b48[11]!) [608469138,794631,704710681,539107364,554041441,551119159338,335676464,270667848,257,81932] 7541547238165896592642288778573,
row (b48[12]!) [813844577,538202154,552373096473,671162375,584385171536,594049,567206379532,302129218,48,0] 7541558199419382601961449016587,
row (b48[13]!) [289539114,704907289,824786912268,558815559687,553911362,608469128,539238436,525384,135248,0] 899048727548367788684640,
row (b48[14]!) [558815559687,608437394,859131938841,671371361,553812040,525354,539100172,270671908,270416,0] 1272688395734081452664796507,
row (b48[15]!) [153191436,839057433,612532231,289539114,402720804,675610672,270671940,540929,539238480,513] 899780544820071244076509,
row (b48[16]!) [738480170,813830241,567371964423,557122,551165249572,541204528,539037721,277160738828,257,0] 3566690399845331652414099121620288,
row (b48[17]!) [704724999,813844577,541524010,633595858305036,538202184,552205357081,567205234724,132,136,0] 11456907283518038295747498258842943,
row (b48[18]!) [809640033,704987148,567205367850,618745860121,551131695176,545391682,276873223,514,393236,0] 16649184661355215268936170781463840,
row (b48[19]!) [813744135,570626073,671432746,551265830924,554320414792,553787489,618745955364,526356,260,0] 36131410849669165780405354288104987417864,
row (b48[20]!) [813844516,704987143,618748052522,552205426708,270733337,564461851164684,528481,528,263240,0] 2745271625410458647534983495472420,
row (b48[21]!) [813844577,339870762,552305987609,620920839,675546184,584386281492,538214412,136,67632,272] 7551439965701093251500275807583,
row (b48[22]!) [539394073,620889130,545591442,675561569,283669217287,551100162068,824776394788,557068,257,0] 7553809452514653897797237654817,
row (b48[23]!) [675553377,838928409,545591442,621150215,552172920868,285344810,538183872,163852,73776,20] 149596897014450591073299721
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq48 : b48 = d48.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified48 : d48.all (quick 10 blocks) = true := by
  decide +kernel

private def d49 : Array Row := #[
row (b49[0]!) [621182983,813827108,671420458,528456,538198082,552046003220,570560537,270729228,263314,48] 63357681317117447687951275988129334565,
row (b49[1]!) [704974873,813844577,635957288967,285286436,551232251924,269619248,541329600,129,526348,66] 7494376178847676739576269206811,
row (b49[2]!) [539299865,541214817,567371964423,756183771156,813830192,550972229668,278540,129,570689616,0] 11953694030800400220681507101656410,
row (b49[3]!) [663649,606594,269635626,552243200025,285344834,584392572935,541360200,537956370,786480,12] 900863282312078704522727,
row (b49[4]!) [554043489,839057433,538251306,679526407,269557796,618610575372,276975682,539246752,528464,0] 900879266357860834032908,
row (b49[5]!) [635957288967,813846625,570820633,538116108,554336125994,671351844,539300000,67632,72,18] 7562726491341283101013482524054,
row (b49[6]!) [704725004,833425031175,567275553834,618880077849,552205439048,554193486866,66,525584,257,0] 63439885210726683748623531146884496653,
row (b49[7]!) [352453674,679743585,608569369,552172978212,551131697218,567103528967,805355532,544,264,18] 17162637981303650232281958651233837829506,
row (b49[8]!) [335695914,608569369,679755873,553911488,838992914,283635695623,266306,73764,525360,526348] 15836526459819448466970744553815335,
row (b49[9]!) [655402,608569369,813846625,552255758372,564358904039436,567103528967,557185,269551664,260,0] 63474984643588700856272564259038031240,
row (b49[10]!) [608569392,813794322,721839792135,551102382122,294924,539295892,276094337060,66,25,540801] 89800981867801922635233058189434056424744,
row (b49[11]!) [541206625,551133794376,621027335,412386103321,593045357586,687464300556,786624,278688,514,0] 902622913339206876105996,
row (b49[12]!) [541206625,579077268,687498936332,552243200025,618877992967,525348,822215752,196626,270402,0] 7576568586081314837508955034824,
row (b49[13]!) [627350601735,587465866,99346,671420441,550984812584,304219216,805503012,393228,526600,516] 28902492145511062343579732671269079655616,
row (b49[14]!) [269635624,551169435696,554355064857,687471673351,822215716,552306050060,612532242,557122,0,0] 63598006728238193904390985705670872263,
row (b49[15]!) [551133794376,138,552104661017,579158023,608444545,412418590732,567205331010,655620,786480,0] 32560524092136264586986444300365349838064,
row (b49[16]!) [822224993,608471065,579141639,270528,564328805769234,393228,263316,671156272,552038645796,0] 26426030703270878099624984611377167703274,
row (b49[17]!) [805447777,587538561,538216596,608567314,285409287,687467464729,565425096179724,532516,40,0] 140685121495151422891960904767197051512009,
row (b49[18]!) [545411169,608471065,842014957575,687538737170,570691722,552172945420,551232276528,129,80,0] 133454160687245160598510309781012262839504,
row (b49[19]!) [344113159,570708106,671385625,545522884,805438482,528768,526416,553747468,537987112,589860] 49434876482392644708164424219514615300994584002354547169103551965723624245556069729,
row (b49[20]!) [587538439,538216644,687484241960,824784815116,539361305,554320406608,576,532640,129,36882] 6379844593626797663278084702567252972639221662882907490,
row (b49[21]!) [594184,289548385,551133855756,579141639,552172916808,687264010265,805470226,528,384,132144] 1180867337900516663970761527654726465824424973736,
row (b49[22]!) [289548385,608471065,579272722,687471673351,553812040,550980618252,135216,786561,526372,257] 154644588761712608988762936056697733876750536096,
row (b49[23]!) [688201735,608471169,289548385,805470233,552305999884,570688644,551030923282,532560,67620,0] 141700150931585061955825797683464832243102
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq49 : b49 = d49.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified49 : d49.all (quick 10 blocks) = true := by
  decide +kernel

private def d50 : Array Row := #[
row (b50[0]!) [809648225,570819660,673513497,567212670983,538214482,558616477748,618760638506,136,0,0] 0,
row (b50[1]!) [673452129,554042444,813842439,551100284980,618777415705,541229138,327722,557192,272,0] 0,
row (b50[2]!) [673484825,541459498,805458017,327687,525388,570695762,540832,576,545538240,270671920] 906104176846279595263485,
row (b50[3]!) [790625,554042410,673480780,538183828,558631124999,335581209,557138,604119088,270528,0] 425201763840,
row (b50[4]!) [813858898,541459498,673263664,270684257,604258311,584388378649,551165239332,540960,0,0] 907288227303872461276668,
row (b50[5]!) [673513497,570819660,805457962,618794196999,538189906,541329505,545456164,553914528,0,0] 29921521156650282776577533,
row (b50[6]!) [822247431,673480780,558749534244,276975713,570621977,327722,538185776,589960,516,258] 425184986622,
row (b50[7]!) [819225,673452129,554042444,551165251626,201375751,554327769170,532738,618760642596,0,0] 0,
row (b50[8]!) [575013970,673468513,604250119,805441561,553812044,335691818,139312,532672,288,525570] 108297630441801218,
row (b50[9]!) [673480780,541459538,805486599,553787489,551119159338,584451231769,604250148,520,258,0] 1623286915283342399597708802,
row (b50[10]!) [673468513,587596876,558681456647,618777415705,541212714,824776411172,264,264384,513,0] 193366275609013028349,
row (b50[11]!) [673468513,839008332,541459498,270496,545456176,142690340,604114969,553975815,513,258] 12918490622,
row (b50[12]!) [673468513,394316,872562730,201363481,554352910418,545423367,132,540936,557314,525360] 1622073857393007825923376636,
row (b50[13]!) [790625,554042410,673464396,618752294919,538183812,570753049,545343524,196628,288,136] 0,
row (b50[14]!) [809664594,673285140,554042410,618794196999,584451231769,551100235852,545456164,264,0,0] 287762810368,
row (b50[15]!) [822218849,689677832217,541459538,180300,558647934983,604246058,551100227604,557320,0,0] 150357444100,
row (b50[16]!) [673468513,574947353,805449810,618752262151,567339454506,520,73776,525570,295104,160] 7641682670647976481923369272838,
row (b50[17]!) [673468513,608568362,302133330,567212670983,805503001,545587248,564326641508388,544,0,0] 7655422114957150715935977506312,
row (b50[18]!) [673468513,554042410,805449810,570761223,554321477657,545554576,538116144,589860,68,0] 7670277394829056307945413805579,
row (b50[19]!) [673468513,612762672,302133330,541229081,584392523783,553975850,786468,264260,525504,0] 915588253399238597150222,
row (b50[20]!) [673468513,813858898,567339454506,528409,75546631,589964,144,295104,557376,538183716] 912007136232361143774734,
row (b50[21]!) [545542241,551131689042,673513497,824818343943,604374058,528648,570689604,540708,192,0] 541164042989680687146186008944633516293883403,
row (b50[22]!) [673468513,604374058,805449810,601572442119,541360153,558681440292,72,525380,264352,0] 7695036200376472999332365207052,
row (b50[23]!) [839004242,673255449,604374058,558681440263,553721892,541335649,538202304,264352,48,0] 915548910656443958969864
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq50 : b50 = d50.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified50 : d50.all (quick 10 blocks) = true := by
  decide +kernel

private def d51 : Array Row := #[
row (b51[0]!) [872452121,673468513,567339454506,551131689042,584392523783,558616477744,541229128,0,0,0] 109353041395713553,
row (b51[1]!) [558236714,673456225,805449810,590116,545587207,584386281497,525360,72,285376580,144] 7714843243328033136232183629333,
row (b51[2]!) [558236714,673517593,805449825,584400961543,551106463780,302137416,532528,160,590082,0] 7739602046473771343135417304601,
row (b51[3]!) [558236714,673452129,805449810,584459632647,525570,545538084,294937,589984,69680,192] 923843171231348811630108,
row (b51[4]!) [612762672,285356129,689644310553,538247328,272826410,805390372,584392523783,545026,0,0] 7764360846669183701362027791902,
row (b51[5]!) [813842529,558236714,673452057,327687,551131689042,557314,285409316,68,589872,163912] 920861574638522228278817,
row (b51[6]!) [558236714,673456225,805449810,558681473031,584388378649,538214468,604258340,72,258,0] 547425324224582621028739346482253733879088661,
row (b51[7]!) [403771434,604291079,558112865,689677832217,805449810,266384,532640,557248,525384,258] 7784167893791003703159153493530,
row (b51[8]!) [839004242,558112865,673513497,604143623,520,551102333000,403771434,278720,264240,36] 925583940769548211605015,
row (b51[9]!) [872579079,558236714,285356129,545554500,551106463780,584386281497,48,266384,642,72] 110619678916740643,
row (b51[10]!) [673517593,541459498,805449825,627350601735,538189844,557138,540708,264240,295056,192] 4606653709701098432665204207312187972040787304134141,
row (b51[11]!) [567206359137,673517593,570819666,833425031175,604022804,554352918600,278688,36,513,0] 65589182697120720855504225768658974206,
row (b51[12]!) [673517593,805449825,541459498,545439751,553721892,544,538214482,590096,270729236,264] 65672178490530479025860691827712067097,
row (b51[13]!) [673517593,553791585,541459498,558664712199,538067016,589984,557320,805390372,264212,0] 931486899517620729415194,
row (b51[14]!) [673517593,285356129,604374058,601572442119,805453860,541360210,545523872,513,73748,0] 13246254596,
row (b51[15]!) [822227041,538251306,558749534244,673480729,570695687,270606384,604143636,528576,144,0] 929717163026557760976380,
row (b51[16]!) [839008263,673517593,618879035412,541335649,538062930,48,553912356,545538240,163912,0] 930306307111680519190015,
row (b51[17]!) [809648225,673222681,551100231728,570819666,567279779847,285409322,604274708,520,68,0] 935028675001925056345600,
row (b51[18]!) [790553,673456225,570819666,538183820,558681473031,553717802,294984,278564,589844,192] 150709732910,
row (b51[19]!) [790610,673285140,538183820,567339454506,558664712199,604143641,570572872,327716,264,0] 150726510127,
row (b51[20]!) [541401264,805449825,570819666,673255449,545456135,604258340,553914410,538183700,288,0] 4635883745905582577700012413478194733782586479347211,
row (b51[21]!) [657433,805449825,604291079,541459498,538066980,570621972,545525842,541000,264260,160] 934480746048081057189374,
row (b51[22]!) [587538439,673480729,558749534244,824784785450,270676065,604246176,528656,196628,513,0] 935029827290248278705676,
row (b51[23]!) [822227041,673255472,403785764,584459632647,618745987097,541261866,294932,532740,513,0] 88933623009218340991847721909759
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq51 : b51 = d51.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified51 : d51.all (quick 10 blocks) = true := by
  decide +kernel

private def d52 : Array Row := #[
row (b52[0]!) [839004242,673452129,567339454506,541229081,344080391,538183872,545538084,576,48,20] 88928661585917629640225868267009,
row (b52[1]!) [813875207,689677832217,541459538,553791585,570704064,604246058,538183748,72,294932,0] 746083790132551828230132471505837043214,
row (b52[2]!) [813778980,673255449,318963719,618879035412,270676065,541393040,570691656,513,540832,0] 10603484903607238362400298,
row (b52[3]!) [822153258,551131689042,673452129,558681473031,554321510425,403775508,590088,544,36,0] 746444685342968586346653954981553716759,
row (b52[4]!) [872595463,545525857,567339454506,302186521,538189860,570568786,673464392,528642,20,0] 10588136060953550995326481,
row (b52[5]!) [553791585,673255449,403744788,851975,570691666,541376584,558616477732,525472,270480,0] 150474851876,
row (b52[6]!) [558236714,673460321,824843485191,604274713,538054738,278564,320,545523872,570572868,0] 1336301803984229308552322077474329,
row (b52[7]!) [558236714,673460321,627350601735,584451231769,538214482,805453860,196656,68,264328,0] 7878251348586065953668173184538,
row (b52[8]!) [673460321,558236714,558681473031,604243993,538214482,285347912,805503012,570564676,0,0] 7883368722722601931641913490952,
row (b52[9]!) [673460321,558236744,604143623,335679530,545570884,824776411172,584386281497,144,513,0] 7888154868896893271623086423575,
row (b52[10]!) [673460321,558236714,839000146,335581209,558631157767,551100223560,147524,589984,48,0] 7878251347405474476041774874136,
row (b52[11]!) [673460321,872562730,403785764,558137480,278600,584386220057,49159,538083396,192,520] 7888313229918577237636142906907,
row (b52[12]!) [673460321,608568368,567237877767,570560537,264212,805390372,532752,538066986,160,320] 4665113782138734265915495495337556798290202810398210,
row (b52[13]!) [274608,608568362,553943047,673285140,285351972,584386220057,786514,532800,525504,72] 112449266594430466,
row (b52[14]!) [673460321,608337945,570819666,558664712199,805453866,553783368,551165239316,264228,0,0] 112167980242056709,
row (b52[15]!) [822247431,673460321,545653808,608469017,551165247530,557076,142690340,270667848,192,0] 7898058393344830222260446340609,
row (b52[16]!) [608568362,281182290,839057433,142655495,673285140,335691812,553783368,532752,258,513] 7903010154093996771375348463107,
row (b52[17]!) [673460321,558749534244,805486599,570495001,551165143060,553943240,604258436,516,258,0] 79264408688740886629309983480630051792381,
row (b52[18]!) [673460321,318971911,570560594,567339454506,541329433,335708180,604127268,768,520,513] 11209587388221671383060536264013712995851,
row (b52[19]!) [587407367,673460321,541459538,551114838058,618745860121,545587360,786564,294932,144,0] 159298411545953724878829070,
row (b52[20]!) [822288420,673460321,541459538,604244100,570495001,538247210,545423380,49159,295056,0] 66253949046522721383298456188050908668,
row (b52[21]!) [838996050,673460321,567339454506,285417479,551165247524,541329433,604143636,48,520,0] 66295254154295435444075107372309102083,
row (b52[22]!) [553922657,612548615,673222681,541459498,584400904260,805502996,551131680850,258,320,0] 7922817195312860847460816291365,
row (b52[23]!) [673460321,541459538,612679687,570560537,538066980,553912480,805445700,196628,327722,0] 241121010030421983497914637366796
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq52 : b52 = d52.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified52 : d52.all (quick 10 blocks) = true := by
  decide +kernel

private def d53 : Array Row := #[
row (b53[0]!) [673460321,612762644,601631105031,270569497,551114903594,163922,805453892,541360320,0,0] 273350803245691725312,
row (b53[1]!) [612762660,673460321,822247431,570560537,538214482,201369620,69680,541329552,327816,0] 2022794411023815788967223315172367826431,
row (b53[2]!) [567339454506,673464417,838995993,551110738002,554321510448,612515876,335683604,7,0,0] 66087724473731307243916983020072941052,
row (b53[3]!) [673460321,822280199,618879035412,541392921,545439812,550972246052,135240,557314,288,0] 7917865434164350183546615268909,
row (b53[4]!) [274514,839057415,567339454506,673513497,558631096417,554321494088,20,576,139300,513] 7922817194738993340129038337580,
row (b53[5]!) [872458260,274608,541459538,689644310553,584400838663,567206350945,532516,136,525504,0] 28742683710029143641982505,
row (b53[6]!) [673460321,872550425,545653842,192,553812036,551100235848,541376648,43028,557063,36] 2022711172099140679116879357629893195277,
row (b53[7]!) [538194002,587596868,872550442,558647885831,673464417,277226754073,528520,20,160,72] 159298410391976689117705743,
row (b53[8]!) [790728,689627563020,394282,558681473031,551106515026,584386154521,294932,540708,576,0] 0,
row (b53[9]!) [790728,673222681,584519337996,553811975,604291204,537989162,558616380436,327824,264,0] 202249352750,
row (b53[10]!) [809664594,673285140,567339454506,318906375,538255492,618745860121,570572812,532672,0,0] 20277253078292805067998767,
row (b53[11]!) [809664537,587596868,673521700,618760642567,558616416353,513,83980,147498,196628,288] 20277845103558332057126448,
row (b53[12]!) [318971911,689677832217,584519337996,813830241,604143636,541212714,540740,525570,260,0] 113549551011341410166870796625011764377137,
row (b53[13]!) [809697322,704921607,552307077168,604274836,545343524,567206355041,335677465,264,513,0] 2080303,
row (b53[14]!) [545542241,805449810,344113159,604374058,552205484057,671352900,516,553781284,544,513] 81391745750228770895560239451578533236235,
row (b53[15]!) [587538439,539111521,541459538,671371306,618777413657,545407012,805470276,538183872,0,0] 22675629565003235139859982,
row (b53[16]!) [704978951,805449810,554042410,558635288673,604016665,554321510448,552205434948,513,0,0] 322265286161,
row (b53[17]!) [688136199,394282,612651168,805449825,584451229721,541360210,48,539164708,258,525380] 112660681685290512,
row (b53[18]!) [551119159338,541459538,627367362567,704907289,805449825,552180191280,567271360548,0,0,0] 38418,
row (b53[19]!) [839004242,612532231,554042410,671371361,554386458649,551106576420,526480,270602288,0,0] 112660372439713292,
row (b53[20]!) [872464391,688404,545653842,567206359137,538214592,69674,541198361,539238544,72,36] 0,
row (b53[21]!) [838993945,738480170,541459538,553791585,558681456647,538183752,552180269092,48,68,0] 751661762053,
row (b53[22]!) [558236714,805449810,344096775,618781607961,671367265,570572868,192,526384,532738,513] 606061174739497510070587503037982,
row (b53[23]!) [558236714,671387730,805449825,627350601735,335677465,551106576432,570689680,526404,0,0] 72248665525844666935823900
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq53 : b53 = d53.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified53 : d53.all (quick 10 blocks) = true := by
  decide +kernel

private def d54 : Array Row := #[
row (b54[0]!) [794706,552188653665,558236714,687270313991,584451229721,538218688,590082,68,144,160] 946908666345401197153825,
row (b54[1]!) [805449810,558236714,604278809,704970759,545538145,552180269124,73776,264384,513,130] 7948197373940007843071357093442,
row (b54[2]!) [738476039,805449810,558236714,539115617,584386154521,551135873096,545587360,270384,0,0] 946843092603404101504537,
row (b54[3]!) [872562695,671359058,558236714,552209678361,545392737,570689676,72,69680,525472,272] 112941847474753059,
row (b54[4]!) [558039082,570819666,813842529,687270313991,552243200025,264332,130,525600,590096,36] 7967383042036480281303849109062,
row (b54[5]!) [558236714,805449810,618752294919,671420441,545538145,539263168,570558536,538183716,0,0] 24396359873965805158365078475795314546225,
row (b54[6]!) [805449825,558236714,552243200025,558664712199,671172644,525456,589954,570689608,264,0] 66760643964851902183757699788330178098,
row (b54[7]!) [721839792135,538251306,571507607649,302133330,604374064,824835084313,526480,532738,0,0] 949206724603692466937399,
row (b54[8]!) [839004242,558236714,671367265,552243200025,618752163847,564326641508388,532672,130,0,0] 951556956290675596916281,
row (b54[9]!) [720938,552243200025,570819666,571507607649,824709267463,538183820,295056,532752,36,0] 7982238323109152353723980187210,
row (b54[10]!) [558236714,551131689042,344113159,805376025,545525857,655618,544,539164708,590096,130] 2908257876535627107543528660684318,
row (b54[11]!) [704978951,558236714,270676065,558631157796,618748053552,805376025,294994,144,514,513] 544094733425706562,
row (b54[12]!) [558236714,839004242,671354977,539304080,618611642393,558547124231,551100252228,272,0,0] 46946578060001474102,
row (b54[13]!) [558236714,612679687,671352929,805439513,551106543698,570691776,526404,327820,147492,0] 4564783410712540212827698,
row (b54[14]!) [558236714,704909394,552188653665,294980,612417543,786468,538247312,264,270729241,130] 4565959245127751710017091,
row (b54[15]!) [612762660,839004242,557975649,335691783,552176123929,687480049706,264352,270384,513,0] 110344285807244851,
row (b54[16]!) [813891591,558236714,551131689042,552238878745,97,264264,590000,671367236,570691714,0] 89199600013712584117210657,
row (b54[17]!) [570819666,270676065,558039082,687513608199,618748053529,147492,813858884,513,526656,0] 952245539145801478964807,
row (b54[18]!) [302133330,558106721,833425031175,704970777,618748067882,552307073060,538052676,272,0,0] 113164670479636014,
row (b54[19]!) [558236714,813858898,552238985264,756184813593,302063623,285345889,557200,525380,260,0] 949786072371955207654982,
row (b54[20]!) [872595463,558236714,687471675428,552205484057,538183820,558618511457,278600,557124,0,0] 13178654243,
row (b54[21]!) [738463786,545653842,538230924,558106784,824770105369,335691783,539238497,36,557128,0] 952147686484800643794507,
row (b54[22]!) [143457,558236714,687513608199,893489549337,558618542162,264336,539238592,557124,513,0] 15217220126244,
row (b54[23]!) [872452121,704909394,558236744,270676065,558647885831,552180318256,513,285282346,130,0] 15217220126277
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq54 : b54 = d54.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified54 : d54.all (quick 10 blocks) = true := by
  decide +kernel

private def d55 : Array Row := #[
row (b55[0]!) [839004242,558236714,738467847,278625,538247328,539004953,72,558616428612,272762928,0] 46946578060396905993,
row (b55[1]!) [538218578,344113159,554042410,584386154521,552188653665,640,520,805439508,576,528576] 8827320649343823293815902649455294434846,
row (b55[2]!) [587538439,541459538,285356129,655402,618781607961,526496,805453892,551100284948,520,0] 72249892952368234311175708,
row (b55[3]!) [688201735,299090,570558489,552188653665,541459504,618745987092,786474,520,525504,68] 1026791558691,
row (b55[4]!) [704978951,299033,552188653665,541459538,604244112,553844778,545392660,537989168,768,0] 52929472744834847029069378,
row (b55[5]!) [687935530,570819666,612532231,539267097,805449825,551165233172,528648,264384,272,48] 122404,
row (b55[6]!) [822153258,598401,671387730,270676065,552239005721,554327801904,570572807,513,133140,0] 113575303670087199,
row (b55[7]!) [688210,612417543,299033,285356129,554042410,276971588,805502996,541393026,525570,514] 113576179885147715,
row (b55[8]!) [672036,794706,554321510425,285376519,136414228,552307068976,589866,570753164,513,72] 11845,
row (b55[9]!) [738496537,538062930,833360069652,553975850,552307068976,292225622023,258,528528,544,0] 834151106938547778,
row (b55[10]!) [872458260,671751,554327769170,539111521,545538116,584386281497,538218626,394288,72,0] 0,
row (b55[11]!) [841981435911,720938,541459538,539267216,532577,584251936793,551165243440,264,258,20] 751779851795,
row (b55[12]!) [588681248793,805486599,539111521,618879035412,671354962,513,545554562,541000,68,272] 6934316250561510176807515301432843,
row (b55[13]!) [561480,687935530,552188653665,545653842,133145,805502983,525572,604274708,48,264352] 8614835966265347596,
row (b55[14]!) [575013970,567206359137,612679687,552176091161,550980620330,671358996,786624,327810,0,0] 72263487052080853298683441,
row (b55[15]!) [612762644,688136199,302133330,588681248793,285282346,539234401,786592,327810,48,513] 72267009802479050153872912,
row (b55[16]!) [575013970,822227041,687496826905,551102332970,612417543,270356,264384,327810,526496,0] 1261933474371427893,
row (b55[17]!) [794706,184623111,671354977,567339454506,574947353,288,538183872,604258444,526356,130] 453089408383447722667101710,
row (b55[18]!) [575013970,567206359137,687513608199,604143641,551165247530,813828164,539164692,260,0,0] 953516633838130420551242,
row (b55[19]!) [575013970,688193578,618745987097,552188653665,833425031175,309374033940,68,525572,0,0] 2563415131554182656,
row (b55[20]!) [575013970,738461721,813794324,335687728,551114838058,309388713991,260,160,540802,514] 21501525005962092596672075,
row (b55[21]!) [872595463,575013960,567206359137,538198058,687496826905,552180318228,545525842,130,0,0] 150466547217,
row (b55[22]!) [738463786,574947353,539279500,545653842,567212640353,72,525380,805453831,270696468,0] 953336348316373964852806,
row (b55[23]!) [872548377,575013970,688132193,558631157767,20,551100231728,69674,264,539263048,160] 9015438429714
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq55 : b55 = d55.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified55 : d55.all (quick 10 blocks) = true := by
  decide +kernel

private def d56 : Array Row := #[
row (b56[0]!) [822227041,575013970,738463786,552205357081,558681440263,525360,270466,270696520,20,0] 6307080477447271962,
row (b56[1]!) [813875207,553979946,539111521,604374052,671383577,570704002,528576,525394,264212,72] 999522513071522670840907334,
row (b56[2]!) [541459538,553791585,671399943,551169441834,813891604,604016665,514,557186,270696520,0] 70165004248444278818460676925465324160583,
row (b56[3]!) [587276295,813858898,552188653665,604374058,671420441,270680100,538214592,130,516,20] 13555992107,
row (b56[4]!) [704974873,833425031175,143442,618879035412,567206289444,541343841,526480,513,130,288] 113155342086469124,
row (b56[5]!) [738476074,570819666,541198361,75546631,794721,551100235812,553980064,539263116,20,0] 67126194155002925366371328991908841007,
row (b56[6]!) [838993945,671841,541459498,538062930,545591456,604258311,36,20,552180318256,264264] 2521658105345,
row (b56[7]!) [822227041,704716807,545653842,551169441834,130,539164697,604243988,541335600,288,36] 6095083924995,
row (b56[8]!) [813875207,608568362,570568786,671352852,551165233188,302186521,539246689,540932,72,0] 1263893113513051660,
row (b56[9]!) [608321578,813858898,553791585,671399943,570621977,539362324,551165233188,266312,258,0] 20145588198862505515,
row (b56[10]!) [608568362,551131689042,813842439,270569497,601568184392,671367265,552239005716,192,0,0] 1263963482265617936,
row (b56[11]!) [394282,794721,688193543,623040954393,551131689042,552188706852,272703536,570558484,0,0] 133926904583549234967027200,
row (b56[12]!) [302133330,608568362,721839792135,833360069652,539164697,538183824,540708,327728,260,0] 168993761687604336483683844,
row (b56[13]!) [608438297,688132138,805449810,558664712199,276957281,570819656,538247204,514,163860,0] 15965331112710329852,
row (b56[14]!) [608568362,805449825,704909337,545392660,551106463780,539279432,540679,327824,264384,0] 20145586360596444675,
row (b56[15]!) [838934535,608307225,688193578,545538208,539238497,538062930,394276,266432,264240,20] 54443454057856097791,
row (b56[16]!) [822227041,704907289,608568362,545525842,539041812,551165233188,277020679,295056,48,0] 20576102371885569532,
row (b56[17]!) [809633817,344113159,567339454506,551131689042,671352929,544,514,545456148,604258340,0] 752005154350,
row (b56[18]!) [587596868,809697322,687465336857,618777427975,552188653665,551173621780,545423442,0,0,0] 752021931568,
row (b56[19]!) [809664537,688201735,604374058,552188653665,294932,570689728,537989168,84004,130,520] 12829050891774,
row (b56[20]!) [704978951,790553,403785764,552188653665,604244112,553844778,550965940272,545554452,0,0] 17072528700932,
row (b56[21]!) [790704,612762644,551131689042,671367210,584392572935,130,552238878745,553912417,68,0] 17966,
row (b56[22]!) [809664594,539279500,598401,525570,335587348,584392523783,133217,671158297,553844772,0] 113856641643857456,
row (b56[23]!) [809664594,612762660,688160775,552188653665,584386154521,201369620,538052656,264,320,0] 13564976638
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq56 : b56 = d56.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified56 : d56.all (quick 10 blocks) = true := by
  decide +kernel

private def d57 : Array Row := #[
row (b57[0]!) [688210,552188653665,809633817,612417543,567339454506,327824,302186516,258,270372,513] 13573299716,
row (b57[1]!) [809633817,738492423,554042410,552188653665,558616461380,276908068,570753044,72,513,0] 89646,
row (b57[2]!) [738508807,790553,570568786,552307073044,151064618,540769,532800,36,270466,538183840] 421376,
row (b57[3]!) [809633817,587530380,738492423,394282,545407073,552188674116,551106463780,258,72,20] 89648,
row (b57[4]!) [570819666,612679687,688132138,805470276,270676065,327705,552180318244,525332,528514,0] 954508870222871661942335,
row (b57[5]!) [805449810,612679687,552176074849,704970777,541459498,567206412324,68,270356,525442,0] 955099166099029275299392,
row (b57[6]!) [813875207,738463769,567339454506,551131689042,554336127073,327716,72,570689556,514,0] 3800787970695736415452251960561164,
row (b57[7]!) [738463769,539279500,833360069652,541459538,570753031,151064618,537993252,540832,258,0] 113645535379441225,
row (b57[8]!) [738463769,541459498,302133330,794631,587335748,539246689,538247188,151068708,264352,0] 113715990029702721,
row (b57[9]!) [545409121,671174698,553978020,584400838663,526528,590209,525580,786568,528432,294937] 1393559352633650711991457464396370166669809637652432467,
row (b57[10]!) [574949401,281167969,551114903594,655367,552307073072,604274824,540864,520,805470292,0] 67501794026572799170489822209799882325,
row (b57[11]!) [281167969,570819668,824843485191,541229081,513,671367204,540994,604114986,526624,520] 8762710771762296837570699177562147762926662659564635731,
row (b57[12]!) [539362388,570699922,612532231,687532445721,553783338,805445729,528656,525360,295104,0] 13611471327737797158719789352755474971761354417117333076,
row (b57[13]!) [679807012,403787818,281167969,570621977,537993264,604258436,540960,786439,516,526496] 67585418134309648350039260955427470932,
row (b57[14]!) [704972825,541459528,281167969,538005546,786439,589956,539246628,540960,545456176,136] 5795524380546154271766101,
row (b57[15]!) [558236714,281167969,558631124999,584453328921,538124324,590112,786512,514,671158320,0] 9423482431127135639850581,
row (b57[16]!) [558236714,627350601735,281167969,824835084313,570755208,671383620,539103312,525360,0,0] 6640156867124090692921370850905687,
row (b57[17]!) [281167969,558172320,604374058,696086773767,514,544,824835084313,538198148,73776,68] 962962380545498902711894,
row (b57[18]!) [558236714,281167969,618794196999,539004953,525634,557248,786564,655432,545423428,80] 1025331240712845326871591723143061283004085395032,
row (b57[19]!) [558236744,688196,281167969,558683525168,201363481,618777419783,805388330,526608,513,0] 962389090810276990594611,
row (b57[20]!) [558236714,281167969,839057433,558513602567,525380,590096,671418404,552041783344,136,0] 104873596573014878039530147643201008193113,
row (b57[21]!) [738234393,558236714,281167969,551131680848,558631125060,570755208,824709267463,514,0,0] 177662807859064430167,
row (b57[22]!) [612762644,822280234,281167969,584453328921,687496839175,539037744,528544,36,513,136] 568676386382608447695732072210902299800012338,
row (b57[23]!) [704712729,612762644,281167969,541261866,567273463844,526468,805355527,513,294992,272] 67790635858146416199278791146813697589
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq57 : b57 = d57.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified57 : d57.all (quick 10 blocks) = true := by
  decide +kernel

private def d58 : Array Row := #[
row (b58[0]!) [281167969,573762,545653796,738476039,805441578,302063636,541229081,538058820,526416,0] 1851894658651,
row (b58[1]!) [281167969,704972825,621151274,545456135,514,805445700,550968041520,516,294932,278564] 217355541629324022299784762,
row (b58[2]!) [536898,318971911,786457,618879035412,671359073,538083396,570691730,540708,514,135248] 11844285549785629243905621,
row (b58[3]!) [587469000,536898,618879035412,687496826905,270496,278535,805455969,525348,539103312,0] 138735455404140057406180950,
row (b58[4]!) [549732449,621151274,570691784,687532445721,551106543636,786439,302139460,526468,48,0] 569469499259987914925701621052753802190693916,
row (b58[5]!) [822288391,549783600,570691609,604022804,276959329,538214546,36,163908,655440,526721] 99362663387717915222093146424863,
row (b58[6]!) [549603425,621151268,584453328921,551106576404,687513608199,805376042,266376,526496,0,0] 217357542813586093171103324,
row (b58[7]!) [536961,738508807,69657,135265,584453333012,553914410,824786886692,538189984,514,80] 17330964835932,
row (b58[8]!) [536898,738467847,587596872,805349396,538058788,552071139353,272779361,302125136,272,0] 138741358362904365121939039,
row (b58[9]!) [536961,620892202,704972820,805380103,551131695172,552188649569,201363481,266288,264,0] 15295187547445678972768028851181824822842,
row (b58[10]!) [549603425,839057415,621151274,687532445721,551114932296,526596,276959280,20,68,136] 13860689734266390427709678876624422,
row (b58[11]!) [549603425,538185770,337776665,738492423,552307073060,822222916,264,163920,48,557076] 644064412811814141161670192,
row (b58[12]!) [553852935,813844577,554454564906,687532445721,513,604143636,539279428,557188,260,12] 15108208946763149984169901918754827287918938485020337752,
row (b58[13]!) [587407367,813844548,541360153,687467479082,604374052,539103329,538249236,12,160,272] 9170428954591082411580810014905668122205,
row (b58[14]!) [612762644,704724999,822218794,541394969,551131695116,539164708,272769121,69680,264,0] 45322977748984173200479059915036477163047,
row (b58[15]!) [688135,541394969,813844577,621151274,526468,551131619348,139332,285409292,36,266288] 7804898393326245190496128474536393823524729411235509820,
row (b58[16]!) [606471204,553922657,679755783,805470233,538183812,557140,554352920648,327722,48,192] 67920443159556155704205089784524346969,
row (b58[17]!) [553922657,403787818,591897,704970759,525348,541204528,805455944,545538240,295044,258] 3141479882971031073,
row (b58[18]!) [839000071,606471216,567271362602,281167969,671352916,551114965028,541229081,520,72,0] 965186649845144913460823,
row (b58[19]!) [606371865,558236714,281167969,805388295,538183728,327816,671367236,168008,532672,544] 12978702824840662978944830269308509,
row (b58[20]!) [281167969,558236714,696120295431,606371865,525584,805503012,570689616,163908,72,132] 8106201592771005129383331808861,
row (b58[21]!) [606471204,281167969,558039082,687513608199,584386154521,786512,538247328,520,136,132] 8112590757865896704657554699873,
row (b58[22]!) [671363169,558236714,584468013063,620924899353,513,545523872,824786886692,192,48,68] 68122942900082051393479236947837716068,
row (b58[23]!) [281167969,558236714,591897,721839792135,564326633115696,786624,532800,302125136,36,0] 967494948444460195892762
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq58 : b58 = d58.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified58 : d58.all (quick 10 blocks) = true := by
  decide +kernel

private def d59 : Array Row := #[
row (b59[0]!) [551110738000,839057433,592257,558681442340,285282346,571501322337,687270313991,132,0,0] 8106032345326922536678641368676,
row (b59[1]!) [606244889,541409322,281167969,528,537993236,558547124231,570819652,655648,768,264328] 2502843165542834853718725214273054,
row (b59[2]!) [592257,822251592,281167969,687530354708,570621977,551100227652,532487,528432,294992,0] 168295160260054914647,
row (b59[3]!) [606113817,281167969,554042410,696120295431,570689732,805470228,538214480,516,272,72] 4800144264694747028343782701248865622123730625734193,
row (b59[4]!) [606471188,805507114,281167969,687513608199,538183760,554386489369,553787428,544,520,0] 969896051590913207684632,
row (b59[5]!) [538194066,606471204,587466948,687496830983,554386489369,805388330,532500,285352033,0,0] 4789450735211,
row (b59[6]!) [554042410,606113817,281167969,584468013063,525360,687496830996,541329568,532676,768,0] 602869010118089487597628814046058044332751005214,
row (b59[7]!) [822157319,281167969,606471216,687530348569,538120234,544,541329544,532640,294992,20] 970562005975056006383158,
row (b59[8]!) [274578,606113817,554042410,721839792135,558616481840,824776426516,516,538214480,320,0] 8140763529277335413573992658460,
row (b59[9]!) [839061529,281167969,606471216,278535,553975850,671352852,545341476,528544,525384,136] 969274045175575695410739,
row (b59[10]!) [675610649,606471188,281167969,558664712199,567206379588,537993252,805388330,136,544,0] 443146364436,
row (b59[11]!) [281167969,606471188,675577881,601631105031,538116132,805388330,558631125060,264264,0,0] 11500786516599995923,
row (b59[12]!) [675627050,606471216,281167969,567237869575,570689561,525384,786452,545423428,139300,0] 971048108827755251050037,
row (b59[13]!) [281167969,403783722,606371865,822280199,570689556,675610672,537993252,545423428,136,0] 30090742030729610783,
row (b59[14]!) [591897,281167969,403744788,859136147463,558616477732,538198084,675610672,528,72,160] 971037731694495907972672,
row (b59[15]!) [679821319,606471204,805376042,281167969,567206379592,288,570560537,541261872,513,20] 208949674836338552492484671061411458595035076147,
row (b59[16]!) [838942727,606113817,281167969,567339454506,679804948,551114903624,541329456,160,192,0] 68001289012061862869125511115778295359,
row (b59[17]!) [281167969,704970759,541459536,591897,551148458056,824835090452,540930,520,139332,36] 966925832708780406513243,
row (b59[18]!) [281167969,704987143,567339454506,606113817,525504,528672,805445652,545523844,73776,0] 967527079951063884903994,
row (b59[19]!) [839010376,592140,558698233863,567339454506,687465399316,541261849,525444,139300,48,0] 208949619799113124631987112738751012366434223653,
row (b59[20]!) [281167969,822153258,606471204,704970777,302186503,525570,528432,545394768,73748,136] 237880357253089586976781862,
row (b59[21]!) [606244889,403787818,558618527841,553984007,570689548,805503024,288,541343880,640,513] 595705892410407357700968061846910624384400815646,
row (b59[22]!) [813844577,403787818,554352967705,557328,567206383688,687530360839,525572,591884,136,0] 271195245626902566497,
row (b59[23]!) [606375961,570819668,554327754849,679755783,538083400,768,540930,335679530,201375756,0] 73900136842421331558
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq59 : b59 = d59.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified59 : d59.all (quick 10 blocks) = true := by
  decide +kernel

private def d60 : Array Row := #[
row (b60[0]!) [813844577,403787818,606375961,584400961543,538247216,264328,72,655372,540804,528544] 352918372762905931870833180169782,
row (b60[1]!) [790570,621026525196,570761362,567237812231,558631096417,551100252244,671125529,192,0,0] 68372680224879126630872506357787049522,
row (b60[2]!) [809650273,403787818,620924899353,696120295431,525570,540936,278564,570621964,163912,0] 1907401608684225731999841892,
row (b60[3]!) [809640033,403787818,704921672,551131695116,558616416304,606113817,567212703751,320,0,0] 971694464603619935934016,
row (b60[4]!) [403787818,839010316,606113817,696120295431,553914465,528648,513,132,285376584,264384] 94652364488393731686,
row (b60[5]!) [403787818,606343193,813830241,721839792135,538183872,554386464816,540708,302139404,0,0] 565531135241981020167245350,
row (b60[6]!) [544968,606375961,687471673351,824786912268,403771434,570689668,545538208,538247216,0,0] 12221505289983290924,
row (b60[7]!) [558236714,606375961,570761362,285409287,687465369648,805445729,525392,532640,132,12] 611475033854470442474173983,
row (b60[8]!) [558236714,813844577,606375961,584400961543,270671940,327812,550997409804,72,655408,0] 238596433403995659613866402823098351157,
row (b60[9]!) [403771434,606375961,584468013063,545409121,551100284940,655432,558112928,805441584,0,0] 574281263026235865596129845197274801195165234,
row (b60[10]!) [558106721,671420458,621026525196,584400969735,545554578,805470233,538001444,270468,0,0] 7127267471375645915661465610497559,
row (b60[11]!) [339902489,558112865,621026525196,696086773767,538198058,824786886692,557188,264384,0,0] 116040203169050136,
row (b60[12]!) [558236714,538251410,606113817,833391509511,270671969,135240,278540,655648,557248,48] 8171853520620556518115430913599,
row (b60[13]!) [704974873,592257,571501322337,277020679,551114903594,824786886692,520,302071820,48,0] 974006072923202374721087,
row (b60[14]!) [838995993,571501322337,671420458,621026525196,558513602567,538069064,270528,272,36,0] 973499075837545882642001,
row (b60[15]!) [839065607,558236714,606212121,558618527841,687471661104,538247328,278564,12,264272,0] 270523816734787798211888738,
row (b60[16]!) [558236714,679743585,570761362,606113817,824801574919,525570,278596,302186508,132,48] 6193952000362833589169121012401766,
row (b60[17]!) [704978951,403783722,571501322337,805343257,538185874,606355588,294924,69680,532672,0] 1605195602072606132421162534,
row (b60[18]!) [558236714,839010372,620895567897,671137799,558616363044,538255492,285352033,196620,0,0] 738376356194494318012186160,
row (b60[19]!) [606471180,679743585,839010372,558170154,283635695623,201363481,138485808,272,258,513] 100478847043738058042794678466468753344777180704,
row (b60[20]!) [813844516,544865,621026525196,704970777,551114838058,302129159,266432,135248,72,258] 842900608882627329500614154575743891085813483753717303,
row (b60[21]!) [558236744,839010372,606113817,558698233863,551102382122,276959329,270671920,12,640,0] 100478795153254742996224544623000018832235669037,
row (b60[22]!) [809650273,606388360,403744788,553918660,558681456647,525570,655385,73764,570507276,0] 28794540950475775530,
row (b60[23]!) [606471216,553984007,679576596,805507097,272711722,302139404,278688,544,538183716,516] 670959887721152325524461299547293446313548575519790151661655011964490
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq60 : b60 = d60.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified60 : d60.all (quick 10 blocks) = true := by
  decide +kernel

private def d61 : Array Row := #[
row (b61[0]!) [822182924,541459498,687538749447,570626073,266386,606216228,20,545523872,294992,513] 60042984608318090775435896339908921263673,
row (b61[1]!) [813844577,606388236,553848874,570499079,394276,554386489369,551102324816,655380,258,0] 155471800133394484808,
row (b61[2]!) [813895728,541459498,606343193,553747468,584468013063,550997401620,640,295058,36,258] 55023412729850353144771083287761769276963,
row (b61[3]!) [545570823,606343193,403783722,824786912268,538190020,704970772,541329544,553721892,0,0] 91774347461337065036682526151332295870059,
row (b61[4]!) [813744135,331922,675577881,606471188,553787489,285376584,81962,538183716,570621964,0] 1267927692892275923952420429,
row (b61[5]!) [659498,538251410,606240793,558664712199,553918561,584519327764,805445668,264204,80,0] 4308800456299,
row (b61[6]!) [331818,675553377,606240793,822222855,403775536,570574860,545341476,270729236,525600,0] 19719093356066,
row (b61[7]!) [570757145,606471188,679788551,554327754849,551100223568,540708,805503018,163912,12,0] 3858109281048104514,
row (b61[8]!) [538251306,149601,841981435911,621026525196,696055316516,570621972,302125081,516,264,0] 3860712185601635858,
row (b61[9]!) [553979946,839057415,679576596,606212121,541335698,403750924,278688,80,264264,525348] 116039464165393956,
row (b61[10]!) [331818,813844516,587596872,302186503,606355588,264204,541229081,671187988,525392,136] 1267927818271688933659893284,
row (b61[11]!) [704974873,813776903,606471188,541214817,540960,551114903594,264240,139300,196620,72] 8170707457081013149252808947256,
row (b61[12]!) [704974873,822222855,621026525196,541360200,545409060,550968049706,276923412,264384,0,0] 3388916605032033847997991,
row (b61[13]!) [790728,606388236,567339454506,551106529316,584451231769,687465399316,545341447,160,0,0] 21295529151011657306,
row (b61[14]!) [809650273,394282,587538439,285409292,620924899353,538183700,545423428,671170596,136,0] 16730735304699992895765834313571938,
row (b61[15]!) [809650273,704978964,403783722,551114907716,620924899353,540930,545308679,12,36,192] 25979503989429130130428134727097908,
row (b61[16]!) [809650248,704987148,606113817,545653808,567237869575,525354,276959329,139284,264260,0] 1995368738999225426902624579499580,
row (b61[17]!) [704978951,822222945,620924899353,403771434,545409060,541261872,264212,80,12,525572] 140264463235640788727135435832495216391720,
row (b61[18]!) [704987143,541459498,813844577,606113817,538185776,567237812292,196628,135240,12,258] 100481625707385416108674792792791617751920817723,
row (b61[19]!) [704917570,872452121,539362388,541214817,545523904,551114903594,567237812231,72,48,0] 4720338583060,
row (b61[20]!) [872550442,704710681,557981793,552307073060,558647820295,538194066,192,69680,272,258] 177803816771972492872,
row (b61[21]!) [738240532,561488,281167969,824801566727,309376124953,558749519920,553912456,513,514,0] 1056325,
row (b61[22]!) [738246663,281167969,575013968,822153258,552239005716,302125081,525384,532738,139330,0] 38908679329379,
row (b61[23]!) [621151274,839061529,281167969,552239005716,538058818,687270313991,528642,520,278564,0] 4006949087382652469
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq61 : b61 = d61.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified61 : d61.all (quick 10 blocks) = true := by
  decide +kernel

private def d62 : Array Row := #[
row (b62[0]!) [608469138,822280234,704724999,552307073060,558616380436,538193986,25,136,335679536,0] 29946548571798398527,
row (b62[1]!) [549603425,738240532,552307073072,570495001,786439,553947272,538263712,276959298,258,0] 37036144252527,
row (b62[2]!) [738496537,549603425,841981435911,584519321620,552180256848,277168066608,538247210,0,0,0] 277537432414151814759,
row (b62[3]!) [872564772,549848144,553848874,671352929,318906375,167839764,570691609,526408,525576,0] 4134478,
row (b62[4]!) [872564772,587276295,549848144,671383577,552176066657,551114969130,270696468,270402,0,0] 889418968612,
row (b62[5]!) [549603425,839000071,671432746,539362340,553912516,564333100730388,604246041,72,48,0] 48150922783,
row (b62[6]!) [839061529,549781650,621151274,671359042,277168096276,266312,285376519,36,526384,513] 3168353243360280612331374134,
row (b62[7]!) [552243200025,738492423,587596866,549732449,551106529316,824772214826,270671892,72,0,0] 82552663586,
row (b62[8]!) [704974873,549848130,805455969,635957288967,538183700,526384,278570,277020708,135240,0] 5809717276884510066396723,
row (b62[9]!) [549603425,621151274,539103257,839000071,551106447380,671367204,331936,192,72,264240] 120883865101959282188,
row (b62[10]!) [704974873,549603425,618879035412,822157319,551131680834,552180318244,270671952,48,0,0] 403988503140054592,
row (b62[11]!) [403744788,549603425,822247431,738492441,525384,570695760,539299888,142673956,132,258] 3122743297618,
row (b62[12]!) [549603425,554042410,539299865,738476039,551100252180,838996048,276891696,139300,72,0] 20800510213680,
row (b62[13]!) [549798048,738467847,839010376,553783393,539004953,525448,403744788,266306,270602288,0] 14736393770544,
row (b62[14]!) [612762672,675627050,544,539067412,540964,824801560601,551106529348,7,270729228,136] 7538331678287,
row (b62[15]!) [612532231,403744788,149601,675610649,539267208,803008,270602288,557122,538001420,264] 2160612146796,
row (b62[16]!) [620920839,813844577,675561514,570689672,552307073072,538218688,69657,67604,327692,0] 56028449874435391037,
row (b62[17]!) [276973665,403783722,822247431,574687257,627335893040,525448,655684,552205484044,20,0] 216654,
row (b62[18]!) [331818,575013960,621051911,276973665,805441561,20,663824,564326691815436,526496,66] 17932438074952,
row (b62[19]!) [331818,276973665,588681248793,696086773767,604374064,135240,841981429772,526356,513,0] 54864,
row (b62[20]!) [813844577,621151274,687496830983,588681248793,537987084,539299976,278660,163860,48,0] 119728619762935170639,
row (b62[21]!) [813844577,553979946,574687257,738476039,552307073072,258,551131684884,135248,163852,0] 4308785188368,
row (b62[22]!) [331818,153191436,574883865,738246663,552307073044,822222914,558647873616,525472,264,0] 1855019,
row (b62[23]!) [704974873,822218794,612663303,541335618,552307081228,538069028,277168096276,196656,0,0] 3226040612414
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq62 : b62 = d62.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified62 : d62.all (quick 10 blocks) = true := by
  decide +kernel

private def d63 : Array Row := #[
row (b63[0]!) [538251410,621151244,838934535,696055333908,554218620953,192,285347882,36,539238448,0] 1405108993554,
row (b63[1]!) [704974873,833425031175,621151274,541360274,526372,551114903618,270671892,99340,72,0] 212520163618898868827377204,
row (b63[2]!) [536961,704907348,893489549337,569360126049,309388713991,551114965034,279315548208,0,0,0] 332195500278190283793301065,
row (b63[3]!) [569486942244,276975713,720938,838930457,343740039175,551102349378,549718096,130,272,0] 804889616577687466396806736,
row (b63[4]!) [302190617,537962516,569486942244,536834,872562695,266376,276957264,704921666,97,48] 332199725157207129926821423,
row (b63[5]!) [403787818,872548377,679743585,277020679,292225615884,569385291848,574883984,525360,0,0] 1892894495533890776759096864,
row (b63[6]!) [575013954,813846625,720921,343740039175,556011592,285282346,564326658293772,295042,0,0] 1285959163769685203895740963098167,
row (b63[7]!) [608568362,813846625,721839792135,302186521,266288,569418850340,264272,133132,66,513] 10787432935420576351607295608229914164793,
row (b63[8]!) [612632724,809640033,704970777,556139532,538001450,283669217287,278594,302123076,36,0] 1882062198479739678356633130,
row (b63[9]!) [839008263,608568362,569360126049,201363481,352485388,564328774311984,679544852,258,0,0] 78418496935282212259273356699425508214285,
row (b63[10]!) [704917570,822222945,608469138,558815559687,264217,539231268,550968049706,135340052,0,0] 1076817,
row (b63[11]!) [153191436,704724999,552373096473,289539114,623040929840,263300,776,525378,540960,72] 1396289,
row (b63[12]!) [153191436,538202154,277193232409,859136147463,598273,526784,691766626352,553780260,0,0] 0,
row (b63[13]!) [813844577,621182983,675546154,552104661017,538251312,292193110028,570564628,72,258,0] 18207012996685,
row (b63[14]!) [538251306,663649,839012418,404787225,635932147719,552172855344,201345036,528513,272,0] 0,
row (b63[15]!) [621152268,704974873,813846625,541261866,302129159,552038637616,551114836004,263186,0,0] 33307659941398,
row (b63[16]!) [704987143,538071082,608569369,302186514,833358989360,553747468,552172920868,260,72,0] 152151529159185663515,
row (b63[17]!) [551169435696,592990896135,635959378956,939560985,552180273249,167845906,528641,66,0,0] 0,
row (b63[18]!) [822224993,552243200025,592975122498,738246663,412392394770,551133724684,516,129,264,0] 12588613346823,
row (b63[19]!) [704974873,822224993,538216596,627467927559,552172978188,283603175460,541106194,80,0,0] 7170451796297129482,
row (b63[20]!) [813846625,673484825,541459538,537997360,584451235847,553844778,590096,160,258,0] 1651,
row (b63[21]!) [673484825,587596876,558616432737,604119047,786514,538247210,270528,272,528544,0] 13857982067,
row (b63[22]!) [673484825,822247500,570819666,558616432737,343740039175,42,590088,516,513,192] 0,
row (b63[23]!) [673456225,872464391,554042410,538218578,545523860,541229081,570703948,192,136,0] 1652
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq63 : b63 = d63.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified63 : d63.all (quick 10 blocks) = true := by
  decide +kernel

private def d64 : Array Row := #[
row (b64[0]!) [809640033,673497164,604374058,538183828,553918471,335581209,532562,557248,160,0] 0,
row (b64[1]!) [394282,813891591,673464417,587466828,538247316,554352910418,25,604246176,36,0] 1651,
row (b64[2]!) [657484,575013970,604250288,567206355041,289603626,805441561,545587207,513,288,0] 13866385011,
row (b64[3]!) [545653842,673468513,893495853063,574890176,567206379596,302125081,538066986,0,0,0] 1653,
row (b64[4]!) [673468513,838995993,541459498,270712908,567271366663,532562,264,576,525504,36] 0,
row (b64[5]!) [574955664,673468513,538062930,554042410,545423367,604243993,786480,192,68,288] 1654,
row (b64[6]!) [805449825,575013970,673513497,618752294919,551119159338,294984,520,553912388,0,0] 977072700852306052122230,
row (b64[7]!) [872464391,673468513,567339454506,295052,574890066,264264,196633,532640,525456,0] 1655,
row (b64[8]!) [673468513,608568362,551131689042,584459632647,805470233,532738,540708,196656,0,0] 116671391746492024,
row (b64[9]!) [673468513,554042410,794706,608337945,75546631,538214540,557200,264384,320,36] 13916833401,
row (b64[10]!) [838934535,608568362,553791585,673513520,545542304,276908068,196633,525456,258,0] 13908444794,
row (b64[11]!) [673468513,604374058,541401264,551131689042,201363481,532738,540740,544,786439,0] 38162940306275698294,
row (b64[12]!) [587538439,673468513,604374058,551131689042,824835084313,532548,528544,144,258,0] 1657,
row (b64[13]!) [839004242,673255449,604374058,545542241,567279779847,554321510448,525348,144,0,0] 13908854392,
row (b64[14]!) [538202154,598401,277004295,805449825,673513497,541360210,570689604,553844772,0,0] 4549385406070,
row (b64[15]!) [819207,612651168,541459538,538247210,689619144752,567206359137,201363481,144,0,0] 542329,
row (b64[16]!) [813842529,587276295,403785764,551119159338,673255449,604274828,541393056,258,0,0] 1659,
row (b64[17]!) [852010,143457,558749534244,541245512,689644310553,538202304,570695687,528,258,0] 1655,
row (b64[18]!) [302133330,541459498,673468513,587276295,851993,558616477732,276987972,525456,0,0] 0,
row (b64[19]!) [558039082,673484825,786514,343982087,270680161,570819652,589984,513,532752,140] 1660,
row (b64[20]!) [813858898,673464417,558170154,306380825,75546631,570819652,589964,525456,258,0] 1661,
row (b64[21]!) [285356129,545558610,558236714,618752294919,673513497,264264,192,786500,513,544] 981071753698804236289660,
row (b64[22]!) [872558640,545558610,558236714,673464417,570572872,270696473,277020679,525380,0,0] 1662,
row (b64[23]!) [558236714,673517616,285356129,627367362567,805390372,570621977,264352,525576,0,0] 117163973014455935
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq64 : b64 = d64.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified64 : d64.all (quick 10 blocks) = true := by
  decide +kernel

private def d65 : Array Row := #[
row (b65[0]!) [673464417,558236714,302133330,570757145,75546631,270729252,525472,589968,776,0] 13983811202,
row (b65[1]!) [673517593,544865,551131689042,545439751,805503018,604258340,557320,394312,258,0] 19860944739423487615,
row (b65[2]!) [673517593,558236714,805449825,604291079,73764,557200,545423442,513,264,264384] 13983811200,
row (b65[3]!) [839004242,558112865,673517593,576,277176459300,538116138,545653808,285376519,0,0] 13967314561,
row (b65[4]!) [558236714,673452129,805449810,344113159,557248,545554500,618745860121,513,272,0] 2367600723580,
row (b65[5]!) [839004242,558178464,673222681,604258311,545407073,525504,403771434,48,260,258] 282240,
row (b65[6]!) [558236714,673452129,612548615,335581209,551131689042,570689604,786624,272,264,0] 19860804001909982844,
row (b65[7]!) [612679687,403771434,272777313,673513497,805449810,570689728,544928,513,36,264] 1664,
row (b65[8]!) [839004242,598401,558112865,335708167,278720,151064618,673452057,525570,48,36] 13967314559,
row (b65[9]!) [143457,570819666,813875207,604016665,558170154,294984,278596,525504,657668,258] 13975422589,
row (b65[10]!) [673452129,794706,318840839,558236714,584386281497,538067012,589964,327840,36,0] 1667,
row (b65[11]!) [872595463,403771434,545525857,558137416,570704012,673222681,270418,264384,513,0] 1662,
row (b65[12]!) [852108,558112865,545653842,673497156,538185770,584266620935,163865,258,192,36] 0,
row (b65[13]!) [538251440,612646919,689619174420,570819666,805503018,541329433,553943180,36,0,0] 985203824863896351540863,
row (b65[14]!) [673517593,553791585,541459498,612679687,551106527268,584386281492,805470290,0,0,0] 151338878592,
row (b65[15]!) [822280234,673517616,394260,612663303,270696473,270433,570568786,538066980,516,0] 1269592896445625971,
row (b65[16]!) [839004242,673464417,612762672,339902489,147492,201369620,540679,528642,525576,0] 117163973056411252,
row (b65[17]!) [813875207,673517593,567206359137,541459538,557248,589866,285286436,525600,20,0] 11180814894722,
row (b65[18]!) [673517593,604291212,813858823,570819666,554321461345,551030925332,73764,528,0,0] 151355655811,
row (b65[19]!) [673517593,143457,813858823,573825,541360210,551114965034,151068708,20,576,258] 0,
row (b65[20]!) [822227041,673517593,545343524,618752294919,570819656,541261866,513,264212,288,0] 13993531002,
row (b65[21]!) [538251440,839057433,541459538,567206359137,532487,657480,604258346,270372,20,0] 14000868993,
row (b65[22]!) [790704,673285140,403785764,538183820,570761223,604274713,553844778,272,532548,0] 0,
row (b65[23]!) [673497156,809648225,538183820,558749534244,567279779847,570621977,604022804,0,0,0] 0
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq65 : b65 = d65.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified65 : d65.all (quick 10 blocks) = true := by
  decide +kernel

private def d66 : Array Row := #[
row (b66[0]!) [809648225,587466892,673521684,604274713,537989162,558631124999,394322,196644,0,0] 0,
row (b66[1]!) [822227041,344113159,528466,673255449,604374058,264228,570691776,520,538214420,0] 1270390111003164287,
row (b66[2]!) [839004242,673452129,567339454506,344113159,541261849,525332,590096,520,264228,0] 1270298937496454776,
row (b66[3]!) [673460321,558170154,318971911,394322,618745958425,805470276,532624,513,544,36] 2264563498623,
row (b66[4]!) [558170154,838996050,673460321,36,209764359,618745987097,538198084,385,532624,0] 5992444116610,
row (b66[5]!) [673460321,558236714,612548615,584451231769,136,278720,294994,538183748,786468,0] 2367634327160,
row (b66[6]!) [673460321,558236714,570621959,612679812,786500,142690340,335708185,144,525570,0] 426216832640,
row (b66[7]!) [598401,839008263,281182290,558170154,673464417,277226754073,136,135216,68,513] 3575438259301432963,
row (b66[8]!) [673460321,872452121,558236714,532752,557248,551100268616,302129220,135250,7,0] 5992454176377,
row (b66[9]!) [673497160,558236714,281182290,872554503,558616416353,570621977,525456,68,36,0] 18996535498203250305,
row (b66[10]!) [593945,673285140,318971911,570699858,554042410,805453860,532612,525570,160,320] 202903664246,
row (b66[11]!) [822247431,558749534244,673460321,608321578,551100293168,302125081,570753044,0,0,0] 705778332920474933335074419,
row (b66[12]!) [819225,281182290,608568362,285417479,553912417,673513492,538066980,48,532612,0] 1636652394615265883695625845,
row (b66[13]!) [608568362,274514,822218849,584451235860,673480729,551100162084,545456135,176,0,0] 1195635,
row (b66[14]!) [673460321,593945,838996050,558681473031,554042440,551030925332,272,258,136,36] 2772597,
row (b66[15]!) [673460321,802823,612762660,557081,42,541393072,302125138,196628,551100227652,0] 22966305851013,
row (b66[16]!) [673460321,612548615,838930457,554336190506,36,135250,264212,541057,320,525448] 2367634310788,
row (b66[17]!) [839004242,539250785,688193543,612762660,554321477657,538116138,283604226096,0,0,0] 0,
row (b66[18]!) [558236714,704978951,552188653665,299090,147524,604112921,805503024,258,520,513] 122498,
row (b66[19]!) [805449810,558106721,612646919,704970777,403771434,539267264,513,130,144,270384] 122499,
row (b66[20]!) [813858898,738476074,544865,539362372,584266620935,538247298,299033,270676016,0,0] 151170,
row (b66[21]!) [704913490,851993,558236714,539111521,545456135,551100235848,292,69680,278658,0] 0,
row (b66[22]!) [813875207,558236714,584455424025,270676065,589860,671383634,539246784,525384,0,0] 14008977026,
row (b66[23]!) [558236714,813891591,270676065,570757145,671172644,604291202,147528,160,513,514] 117597902175471235
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq66 : b66 = d66.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified66 : d66.all (quick 10 blocks) = true := by
  decide +kernel

private def d67 : Array Row := #[
row (b67[0]!) [403785764,557975649,339886122,833425031175,704907289,539246732,538214472,576,0,0] 1398403,
row (b67[1]!) [331818,813858823,756184813593,570568786,558236744,133168,539246689,295056,513,0] 14017365638,
row (b67[2]!) [558236714,805486599,552188653665,584455424025,738467876,545554514,538183752,0,0,0] 192510517841867466363,
row (b67[3]!) [558236714,570568786,738508807,552243200025,532577,538052644,768,264,258,147528] 14019075705,
row (b67[4]!) [558236714,819282,143457,756191117319,552243200025,558631094308,147528,525570,0,0] 2735739,
row (b67[5]!) [756184813593,813858884,558236714,539111521,318840839,538185810,320,130,557200,0] 1671,
row (b67[6]!) [822216801,704913490,612515847,552209678361,403744788,528642,538247308,68,48,0] 0,
row (b67[7]!) [575013970,738508807,567206359137,327722,813842500,136388628,552176091161,513,0,0] 36486,
row (b67[8]!) [587466892,813778980,738492423,541229081,539362376,551169441834,136414228,272,0,0] 0,
row (b67[9]!) [809697322,598401,688193543,539279500,584386154521,283604255764,84004,525472,0,0] 0,
row (b67[10]!) [809648170,311436,598401,688210,553975815,270602265,526433,192,276957204,525348] 0,
row (b67[11]!) [553978020,805392426,545409121,557328,539362352,604274713,516,655367,525580,200] 54180319374129606919456392,
row (b67[12]!) [598162,671363169,337809433,554042410,538058836,570703879,805503024,514,516,288] 791618041128725777112798857,
row (b67[13]!) [574949401,805455969,545653844,604143623,538198216,671363120,540714,539263108,0,0] 14042545801,
row (b67[14]!) [281167969,403787818,574949401,655367,135216,612647072,553943176,786624,513,514] 8792838243979,
row (b67[15]!) [663649,574949401,403787818,604254354,567237808200,824835096583,160,514,513,272] 4205863546506,
row (b67[16]!) [574949512,403787818,281167969,655367,786564,532672,540832,589849,525616,526408] 1744259190215051984584588937,
row (b67[17]!) [561344,403787818,281167969,545423367,618777415705,802952,640,514,537993264,322] 2804482443787731670906439306,
row (b67[18]!) [704972825,612762660,281167969,554336190506,553787399,805441584,538214484,514,0,0] 8792857976458,
row (b67[19]!) [539362388,541214817,663559,337678361,525360,819272,604254368,553783338,272,192] 2551421,
row (b67[20]!) [545090,688135,281167969,539172912,525354,618777415705,545653796,786512,278596,0] 52874,
row (b67[21]!) [612532231,558236714,281167969,655385,551167336484,786624,570560592,539279428,0,0] 117961514075260554,
row (b67[22]!) [544865,704972825,612762660,824835096583,552205422672,538194066,285282346,136,0,0] 14060232325,
row (b67[23]!) [558039082,663874,838930457,281167969,618760667143,80,537993252,385,539103280,0] 41898482265724
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq67 : b67 = d67.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified67 : d67.all (quick 10 blocks) = true := by
  decide +kernel

private def d68 : Array Row := #[
row (b68[0]!) [704972825,281167969,612762644,541261866,822222855,135216,68,81956,526624,513] 65113333680354952836,
row (b68[1]!) [536880,621151274,805511175,570495001,551106529316,671418388,539103329,260,160,0] 38514132475530,
row (b68[2]!) [536961,839010372,620920839,687532445721,537962516,552188645473,266440,270384,0,0] 196978511606289270400,
row (b68[3]!) [403787818,538194066,696120295431,839057433,540769,606355492,528544,132,264264,0] 1764994,
row (b68[4]!) [606244889,558236714,545603591,281167969,786480,538214536,557314,655432,192,68] 118019805483775615,
row (b68[5]!) [679755873,606351520,838942727,558236714,36,538069060,335679536,196633,264264,0] 20294152715897597567,
row (b68[6]!) [281167969,558236714,591897,704970759,525444,805445700,545571008,264272,73764,0] 2539416309379,
row (b68[7]!) [704987143,606471204,281167969,558039082,538054728,302059545,264328,520,768,48] 42946393132672,
row (b68[8]!) [558236714,819346,606113817,558698233863,270671969,551110770736,655428,132,72,0] 170239573075153002004743821,
row (b68[9]!) [679821348,606471216,805507114,281167969,540930,541360153,163912,557063,513,20] 2969536687075882195253470681966207,
row (b68[10]!) [839010376,606113817,696055333908,285413418,567271391239,538194000,541459504,0,0,0] 151005770905069231749,
row (b68[11]!) [606471204,805507114,704970777,281167969,541376648,545523792,553721863,513,20,0] 118403,
row (b68[12]!) [822284330,281167969,704970777,606471188,545554439,554321387568,139344,513,36,0] 915072,
row (b68[13]!) [675547233,839010376,591897,540940,545653796,551030925332,344071,139312,163908,0] 3845103339140,
row (b68[14]!) [809650273,704978951,403787818,295044,553787428,196633,606355468,520,525360,258] 15922551223940,
row (b68[15]!) [558178464,538218642,679755783,403771434,606212121,805405708,196656,557136,258,0] 890491,
row (b68[16]!) [606375961,352456746,813844577,671162375,544960,139332,570819596,160,264240,513] 8309166958460770937897721681528,
row (b68[17]!) [538251306,606471180,679755873,839010376,544928,283669217287,270667801,80,36,0] 929411,
row (b68[18]!) [704974873,558039082,813776903,621026525196,538069028,139361,285347912,288,258,0] 172768006238303719045,
row (b68[19]!) [541459538,673484825,813846625,587466828,327840,618760642567,196650,513,0,0] 0,
row (b68[20]!) [872554503,673484825,587596876,525354,558616432737,528656,276987986,192,0,0] 0,
row (b68[21]!) [554042444,673468513,872550442,574883865,538190000,558647934983,139346,0,0,0] 0,
row (b68[22]!) [344113159,805449810,673468513,574883865,538116138,532548,590209,540960,0,0] 0,
row (b68[23]!) [872595463,673468513,574816281,545653842,513,553717802,295052,72,264,258] 0
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq68 : b68 = d68.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified68 : d68.all (quick 10 blocks) = true := by
  decide +kernel

private def d69 : Array Row := #[
row (b69[0]!) [608568362,673468513,570568786,344113159,805503001,540930,532516,525600,0,0] 1679,
row (b69[1]!) [587538439,673468513,608568362,551131689042,805470233,545456164,264336,0,0,0] 0,
row (b69[2]!) [839004242,673521700,623040954393,541057,551119159338,545407073,49159,0,0,0] 1679,
row (b69[3]!) [587596872,673468513,335581209,794631,551131689042,608321578,264384,160,0,0] 0,
row (b69[4]!) [558236714,657505,805449810,538255536,604278809,520,570689728,278535,68,0] 0,
row (b69[5]!) [794721,538218578,558236714,184623111,270602265,278668,657728,557248,576,0] 0,
row (b69[6]!) [872595463,673464417,558236714,538218568,264217,143442,520,570695872,68,0] 0,
row (b69[7]!) [394322,673517593,805449825,612548615,570704064,545056,525570,270372,42,0] 1680,
row (b69[8]!) [558236714,673517593,805449825,612515847,311488,163922,557320,538183716,0,0] 0,
row (b69[9]!) [839057415,394322,538251306,544865,612647072,657433,143408,264336,270372,0] 1680,
row (b69[10]!) [544865,538251306,570819666,813875207,673480729,604258444,73764,264384,0,0] 0,
row (b69[11]!) [673517593,794721,558236714,604291212,72,163922,192,570572807,525348,258] 0,
row (b69[12]!) [657732,802858,612762660,551131689042,541329505,277004295,570621972,25,0,0] 18063,
row (b69[13]!) [331952,819225,541459538,553791585,612646919,673456148,196650,538183716,0,0] 1680,
row (b69[14]!) [813875207,331818,570568786,756184813593,558236744,539246689,538214530,0,0,0] 0,
row (b69[15]!) [756184813593,813858823,558236744,570568786,551169441834,311426,526433,0,0,0] 0,
row (b69[16]!) [539279560,786529,557140,671418393,516,589988,538194066,554042410,532487,0] 0,
row (b69[17]!) [587407367,805474329,541459498,532626,655444,525634,514,590096,274529,288] 0,
row (b69[18]!) [574949401,822288391,539362388,281167969,604274820,640,525354,532640,48,0] 0,
row (b69[19]!) [561474,612679687,655402,538194066,539103329,768,541057,163865,192,139348] 0,
row (b69[20]!) [558172296,612762660,704724999,525580,539164697,805441578,149601,311364,0,0] 925328,
row (b69[21]!) [606244889,281167969,558236714,839057415,525570,532816,48,139332,72,640] 26986487938704,
row (b69[22]!) [704987143,606375961,558236714,813844577,525384,196620,139332,132,264240,0] 270581944301339853149591183,
row (b69[23]!) [657433,819207,593962,558749534244,567206359137,538255536,282816,0,0,0] 0
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq69 : b69 = d69.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified69 : d69.all (quick 10 blocks) = true := by
  decide +kernel

private def d70 : Array Row := #[
row (b70[0]!) [558236714,839004242,331952,657505,612646919,264217,525576,36,192,0] 0
]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem eq70 : b70 = d70.map Row.blocks := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem verified70 : d70.all (quick 10 blocks) = true := by
  decide +kernel

private def rows : Array Row := d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 ++ d7 ++ d8 ++ d9 ++ d10 ++ d11 ++ d12 ++ d13 ++ d14 ++ d15 ++ d16 ++ d17 ++ d18 ++ d19 ++ d20 ++ d21 ++ d22 ++ d23 ++ d24 ++ d25 ++ d26 ++ d27 ++ d28 ++ d29 ++ d30 ++ d31 ++ d32 ++ d33 ++ d34 ++ d35 ++ d36 ++ d37 ++ d38 ++ d39 ++ d40 ++ d41 ++ d42 ++ d43 ++ d44 ++ d45 ++ d46 ++ d47 ++ d48 ++ d49 ++ d50 ++ d51 ++ d52 ++ d53 ++ d54 ++ d55 ++ d56 ++ d57 ++ d58 ++ d59 ++ d60 ++ d61 ++ d62 ++ d63 ++ d64 ++ d65 ++ d66 ++ d67 ++ d68 ++ d69 ++ d70

private theorem project : blocks = rows.map Row.blocks := by
  simp only [blocks, rows, Array.map_append, ← eq0, ← eq1, ← eq2, ← eq3, ← eq4, ← eq5, ← eq6, ← eq7, ← eq8, ← eq9, ← eq10, ← eq11, ← eq12, ← eq13, ← eq14, ← eq15, ← eq16, ← eq17, ← eq18, ← eq19, ← eq20, ← eq21, ← eq22, ← eq23, ← eq24, ← eq25, ← eq26, ← eq27, ← eq28, ← eq29, ← eq30, ← eq31, ← eq32, ← eq33, ← eq34, ← eq35, ← eq36, ← eq37, ← eq38, ← eq39, ← eq40, ← eq41, ← eq42, ← eq43, ← eq44, ← eq45, ← eq46, ← eq47, ← eq48, ← eq49, ← eq50, ← eq51, ← eq52, ← eq53, ← eq54, ← eq55, ← eq56, ← eq57, ← eq58, ← eq59, ← eq60, ← eq61, ← eq62, ← eq63, ← eq64, ← eq65, ← eq66, ← eq67, ← eq68, ← eq69, ← eq70]

private theorem verified : rows.all (quick 10 blocks) = true := by
  simp only [rows, Array.all_append, verified0, verified1, verified2, verified3, verified4, verified5, verified6, verified7, verified8, verified9, verified10, verified11, verified12, verified13, verified14, verified15, verified16, verified17, verified18, verified19, verified20, verified21, verified22, verified23, verified24, verified25, verified26, verified27, verified28, verified29, verified30, verified31, verified32, verified33, verified34, verified35, verified36, verified37, verified38, verified39, verified40, verified41, verified42, verified43, verified44, verified45, verified46, verified47, verified48, verified49, verified50, verified51, verified52, verified53, verified54, verified55, verified56, verified57, verified58, verified59, verified60, verified61, verified62, verified63, verified64, verified65, verified66, verified67, verified68, verified69, verified70, Bool.and_self]

private theorem accepted : certified 10 rows = true :=
  certified_of_quick 10 rows blocks project verified

end E19TenData

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro L small linear _ _ _ _ upper
  exact E19TenCert.solve (n := 10) (by decide) E19TenData.rows ⟨0, by decide⟩ rfl
    E19TenData.accepted L (fun A h => ⟨small A h, upper A h⟩) linear
