/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted finite-cardinal Erdős 590 proof in lefttosolve2/open-math-agents,
commit cee0a6c644be72d5a27c43f1c6a17e1dde067a92, Git blob f0e4f908e2321e6538488fcb6c9379f26f25f0ee.
Original proof: open-math-agents contributors; mathematical argument of Milner and Larson.
The proof bodies are unchanged. Imports and the exported theorem are adapted to the w19 helper collection.
-/
import W19ChangPart2

namespace Erdos590Finite
open Cardinal Ordinal Filter Set
open scoped Classical

/- ### Section 3: Interaction Schemes, Deterministic Decoder, Lemma 3.11 & Lemma 3.6 -/

def accLengths (acc : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | l :: ls => (acc + l.length) :: accLengths (acc + l.length) ls

def interact : List (List ℕ) → List (List ℕ) → List ℕ
  | [], ys => ys.flatten
  | xs, [] => xs.flatten
  | x :: xs, y :: ys => x ++ y ++ interact xs ys

lemma accLengths_length (acc : ℕ) (ls : List (List ℕ)) :
    (accLengths acc ls).length = ls.length := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih => simp [accLengths, ih]

def diffs (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => (c - prev) :: diffs c cs

lemma diffs_accLengths (acc : ℕ) (ls : List (List ℕ)) :
    diffs acc (accLengths acc ls) = ls.map List.length := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    rw [accLengths, diffs, Nat.add_sub_cancel_left, ih]
    rfl

lemma sum_map_length (ls : List (List ℕ)) :
    (ls.map List.length).sum = ls.flatten.length :=
  List.length_flatten.symm

def deinteract : List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | [], [], _ => ([], [])
  | [], lb :: lbs, rem => ([], rem.take (lb + lbs.sum))
  | la :: las, [], rem => (rem.take (la + las.sum), [])
  | la :: las, lb :: lbs, rem =>
    let a := rem.take la
    let r1 := rem.drop la
    let b := r1.take lb
    let r2 := r1.drop lb
    let p := deinteract las lbs r2
    (a ++ p.1, b ++ p.2)

lemma deinteract_interact :
    ∀ (as bs : List (List ℕ)),
      deinteract (as.map List.length) (bs.map List.length) (interact as bs) =
        (as.flatten, bs.flatten)
  | [], [] => rfl
  | [], b :: bs => by
    simp only [List.map_nil, List.map_cons, interact, deinteract, List.flatten_nil,
      List.flatten_cons, Prod.mk.injEq, true_and]
    rw [sum_map_length, ← List.length_append, List.take_length]
  | a :: as, [] => by
    simp only [List.map_nil, List.map_cons, interact, deinteract, List.flatten_nil,
      List.flatten_cons, Prod.mk.injEq, and_true]
    rw [sum_map_length, ← List.length_append, List.take_length]
  | a :: as, b :: bs => by
    simp only [List.map_cons, interact, deinteract, List.flatten_cons]
    rw [List.append_assoc, List.take_left, List.drop_left, List.take_left, List.drop_left,
      deinteract_interact as bs]

lemma interact_length :
    ∀ (as bs : List (List ℕ)), (interact as bs).length = as.flatten.length + bs.flatten.length
  | [], bs => by simp [interact]
  | a :: as, [] => by simp [interact]
  | a :: as, b :: bs => by
    simp only [interact, List.flatten_cons, List.length_append, interact_length as bs]
    omega

def decodeForm (ka kb : ℕ) (zs : List ℕ) : List ℕ × List ℕ :=
  let c := zs.take ka
  let r1 := zs.drop ka
  match diffs 0 c with
  | [] => ([], [])
  | la :: las =>
    let a := r1.take la
    let r2 := r1.drop la
    let d := r2.take kb
    let r3 := r2.drop kb
    match diffs 0 d with
    | [] => ([], [])
    | lb :: lbs =>
      let b := r3.take lb
      let r4 := r3.drop lb
      let p := deinteract las lbs r4
      (a ++ p.1, b ++ p.2)

def FormBody (ka kb : ℕ) (x y zs : List ℕ) : Prop :=
  ∃ (a : List ℕ) (as : List (List ℕ)) (b : List ℕ) (bs : List (List ℕ)),
    x.length < y.length ∧
    x = (a :: as).flatten ∧
    y = (b :: bs).flatten ∧
    (∀ u ∈ a :: as, u ≠ []) ∧
    (∀ v ∈ b :: bs, v ≠ []) ∧
    (a :: as).length = ka ∧
    (b :: bs).length = kb ∧
    zs = accLengths 0 (a :: as) ++ a ++ accLengths 0 (b :: bs) ++ b ++ interact as bs ∧
    StrictSorted zs

def kaOf (l : ℕ) : ℕ := l / 2 + 1
def kbOf (l : ℕ) : ℕ := (l + 1) / 2

lemma decodeForm_of_formBody {ka kb : ℕ} {x y zs : List ℕ}
    (h : FormBody ka kb x y zs) : decodeForm ka kb zs = (x, y) := by
  rcases h with ⟨a, as, b, bs, _, rfl, rfl, _, _, hka, hkb, rfl, _⟩
  have hclen : (accLengths 0 (a :: as)).length = ka := by rw [accLengths_length, hka]
  have hdlen : (accLengths 0 (b :: bs)).length = kb := by rw [accLengths_length, hkb]
  unfold decodeForm
  simp only [List.append_assoc]
  rw [← hclen, List.take_left, List.drop_left, diffs_accLengths, List.map_cons]
  dsimp only
  rw [List.take_left, List.drop_left, ← hdlen, List.take_left, List.drop_left,
    diffs_accLengths, List.map_cons]
  dsimp only
  rw [List.take_left, List.drop_left, deinteract_interact]
  simp

lemma formBody_length {ka kb : ℕ} {x y zs : List ℕ}
    (h : FormBody ka kb x y zs) : zs.length = ka + kb + x.length + y.length := by
  rcases h with ⟨a, as, b, bs, _, rfl, rfl, _, _, hka, hkb, rfl, _⟩
  have hclen : (accLengths 0 (a :: as)).length = ka := by rw [accLengths_length, hka]
  have hdlen : (accLengths 0 (b :: bs)).length = kb := by rw [accLengths_length, hkb]
  simp only [List.length_append, hclen, hdlen, interact_length, List.flatten_cons]
  omega

lemma schemes_thin (ka kb : ℕ) :
    ∀ zs ∈ { z | ∃ x y, FormBody ka kb x y z },
      ∀ zs' ∈ { z | ∃ x y, FormBody ka kb x y z },
        zs <+: zs' → zs = zs' := by
  rintro zs ⟨x, y, h1⟩ zs' ⟨x', y', h2⟩ hpre
  rcases h1 with ⟨a, as, b, bs, _, rfl, rfl, _, _, hka, hkb, rfl, _⟩
  rcases h2 with ⟨a', as', b', bs', _, rfl, rfl, _, _, hka', hkb', rfl, _⟩
  have hclen : (accLengths 0 (a :: as)).length = ka := by rw [accLengths_length, hka]
  have hclen' : (accLengths 0 (a' :: as')).length = ka := by rw [accLengths_length, hka']
  have hdlen : (accLengths 0 (b :: bs)).length = kb := by rw [accLengths_length, hkb]
  have hdlen' : (accLengths 0 (b' :: bs')).length = kb := by rw [accLengths_length, hkb']
  obtain ⟨rest, hrest⟩ := hpre
  have hc_eq : accLengths 0 (a :: as) = accLengths 0 (a' :: as') := by
    have htake := congrArg (List.take ka) hrest
    simp only [List.append_assoc] at htake
    rw [← hclen, List.take_left, hclen, ← hclen', List.take_left] at htake
    exact htake
  have hlenA_eq : (a :: as).map List.length = (a' :: as').map List.length := by
    rw [← diffs_accLengths 0 (a :: as), ← diffs_accLengths 0 (a' :: as'), hc_eq]
  have ha_len : a.length = a'.length := by
    have := congrArg List.head? hlenA_eq
    simpa using this
  have hx_len : (a :: as).flatten.length = (a' :: as').flatten.length := by
    rw [← sum_map_length, ← sum_map_length, hlenA_eq]
  have hd_eq : accLengths 0 (b :: bs) = accLengths 0 (b' :: bs') := by
    have hdrop := congrArg (fun l => (l.drop (ka + a.length)).take kb) hrest
    simp only [List.append_assoc] at hdrop
    have hL : ((accLengths 0 (a :: as) ++ (a ++ (accLengths 0 (b :: bs) ++
        (b ++ (interact as bs ++ rest))))).drop (ka + a.length)).take kb =
        accLengths 0 (b :: bs) := by
      rw [← List.append_assoc (accLengths 0 (a :: as)) a,
        show ka + a.length = (accLengths 0 (a :: as) ++ a).length by simp [hclen],
        List.drop_left, ← hdlen, List.take_left]
    have hR : ((accLengths 0 (a' :: as') ++ (a' ++ (accLengths 0 (b' :: bs') ++
        (b' ++ interact as' bs')))).drop (ka + a.length)).take kb =
        accLengths 0 (b' :: bs') := by
      rw [ha_len, ← List.append_assoc (accLengths 0 (a' :: as')) a',
        show ka + a'.length = (accLengths 0 (a' :: as') ++ a').length by simp [hclen'],
        List.drop_left, ← hdlen', List.take_left]
    rw [hL, hR] at hdrop
    exact hdrop
  have hlenB_eq : (b :: bs).map List.length = (b' :: bs').map List.length := by
    rw [← diffs_accLengths 0 (b :: bs), ← diffs_accLengths 0 (b' :: bs'), hd_eq]
  have hy_len : (b :: bs).flatten.length = (b' :: bs').flatten.length := by
    rw [← sum_map_length, ← sum_map_length, hlenB_eq]
  have htot : (accLengths 0 (a :: as) ++ a ++ accLengths 0 (b :: bs) ++ b ++ interact as bs).length =
      (accLengths 0 (a' :: as') ++ a' ++ accLengths 0 (b' :: bs') ++ b' ++ interact as' bs').length := by
    simp only [List.length_append, hclen, hclen', hdlen, hdlen', interact_length]
    simp only [List.flatten_cons, List.length_append] at hx_len hy_len
    omega
  have hrest_nil : rest = [] := by
    have hlen := congrArg List.length hrest
    rw [List.length_append, htot] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  simpa [hrest_nil] using hrest

lemma larson_lemma_3_6 (g : List ℕ → List ℕ → Bool) :
    ∃ (e : ℕ → ℕ) (j : ℕ → Bool),
      StrictMono e ∧ 1 ≤ e 0 ∧
      ∀ l ≥ 1, ∀ x y zs, FormBody (kaOf l) (kbOf l) x y zs →
        (∀ u ∈ zs, e l < u ∧ u ∈ Set.range e) → g x y = j l := by
  let step : ℕ → { p : Set ℕ × Bool // p.1.Infinite } →
      { p : Set ℕ × Bool // p.1.Infinite } := fun k cur =>
    let x := Nat.nth (· ∈ cur.1.1) 0
    have htail : { y ∈ cur.1.1 | x < y }.Infinite := infinite_gt_nat cur.2 x
    let F : Set (List ℕ) := { z | ∃ a b, FormBody (kaOf (k + 1)) (kbOf (k + 1)) a b z }
    have hF_sort : ∀ z ∈ F, StrictSorted z := by
      rintro z ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hs⟩; exact hs
    have hF_thin : ∀ z ∈ F, ∀ z' ∈ F, z <+: z' → z = z' := schemes_thin _ _
    let col : List ℕ → Bool := fun z =>
      let p := decodeForm (kaOf (k + 1)) (kbOf (k + 1)) z
      g p.1 p.2
    let ex := nash_williams F hF_sort hF_thin col _ htail
    let b := Classical.choose ex
    let ex2 := Classical.choose_spec ex
    let B := Classical.choose ex2
    let hB := Classical.choose_spec ex2
    ⟨(B, b), hB.2.1⟩
  let startSet : Set ℕ := { n : ℕ | 1 ≤ n }
  have hstart_inf : startSet.Infinite :=
    (infinite_gt_nat Set.infinite_univ 0).mono (fun _ h => h.2)
  let seq : ℕ → { p : Set ℕ × Bool // p.1.Infinite } :=
    Nat.rec ⟨(startSet, false), hstart_inf⟩ (fun k cur => step k cur)
  let e : ℕ → ℕ := fun k => Nat.nth (· ∈ (seq k).1.1) 0
  let j : ℕ → Bool := fun k => (seq k).1.2
  have he_mem : ∀ k, e k ∈ (seq k).1.1 := fun k => Nat.nth_mem_of_infinite (seq k).2 0
  have hstep_sub : ∀ k, (seq (k + 1)).1.1 ⊆ { y ∈ (seq k).1.1 | e k < y } := by
    intro k
    let cur := seq k
    let x := Nat.nth (· ∈ cur.1.1) 0
    have htail : { y ∈ cur.1.1 | x < y }.Infinite := infinite_gt_nat cur.2 x
    let F : Set (List ℕ) := { z | ∃ a b, FormBody (kaOf (k + 1)) (kbOf (k + 1)) a b z }
    have hF_sort : ∀ z ∈ F, StrictSorted z := by
      rintro z ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hs⟩; exact hs
    have hF_thin : ∀ z ∈ F, ∀ z' ∈ F, z <+: z' → z = z' := schemes_thin _ _
    let col : List ℕ → Bool := fun z =>
      let p := decodeForm (kaOf (k + 1)) (kbOf (k + 1)) z
      g p.1 p.2
    have hB := Classical.choose_spec (Classical.choose_spec
      (nash_williams F hF_sort hF_thin col _ htail))
    exact hB.1
  have hstep_mono_col : ∀ k z,
      (∃ a b, FormBody (kaOf (k + 1)) (kbOf (k + 1)) a b z) →
      ListAllIn z (seq (k + 1)).1.1 →
      (let p := decodeForm (kaOf (k + 1)) (kbOf (k + 1)) z; g p.1 p.2) = j (k + 1) := by
    intro k z hzF hzB
    let cur := seq k
    let x := Nat.nth (· ∈ cur.1.1) 0
    have htail : { y ∈ cur.1.1 | x < y }.Infinite := infinite_gt_nat cur.2 x
    let F : Set (List ℕ) := { z | ∃ a b, FormBody (kaOf (k + 1)) (kbOf (k + 1)) a b z }
    have hF_sort : ∀ z ∈ F, StrictSorted z := by
      rintro z ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hs⟩; exact hs
    have hF_thin : ∀ z ∈ F, ∀ z' ∈ F, z <+: z' → z = z' := schemes_thin _ _
    let col : List ℕ → Bool := fun z =>
      let p := decodeForm (kaOf (k + 1)) (kbOf (k + 1)) z
      g p.1 p.2
    have hB := Classical.choose_spec (Classical.choose_spec
      (nash_williams F hF_sort hF_thin col _ htail))
    exact hB.2.2 z hzF hzB
  have hseq_anti : ∀ {m n}, m ≤ n → (seq n).1.1 ⊆ (seq m).1.1 := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact Subset.rfl
    | succ n _ ih => exact Set.Subset.trans (fun y hy => (hstep_sub n hy).1) ih
  have he_mono : StrictMono e := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact (hstep_sub k (he_mem (k + 1))).2
  refine ⟨e, j, he_mono, he_mem 0, fun l hl x y zs hfb hzs => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have hzs_in : ListAllIn zs (seq (k + 1)).1.1 := by
    intro u hu
    obtain ⟨hgt, ⟨r, rfl⟩⟩ := hzs u hu
    have hle : k + 1 ≤ r := by
      have hlt : k + 1 < r := (he_mono.lt_iff_lt (a := k + 1) (b := r)).mp hgt
      omega
    exact hseq_anti hle (he_mem r)
  have hcol := hstep_mono_col k zs ⟨x, y, hfb⟩ hzs_in
  rw [decodeForm_of_formBody hfb] at hcol
  exact hcol

end Erdos590Finite
