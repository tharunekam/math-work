import OMAReductions.R_oeis_a164735_R1_H2_R1

/-!
Research draft: full exceptional-family coverage for the existing registered
statement oeis-a164735.R1.H2.R1.H1. No new reduction or changed target is used.

Credits: Billy Lubanski's recovered coverage/zero-count/column bridge is reused
from commit9bcbb465a8b4c731475b6fb589f2a359ad185b46. The canonical parent work is
credited to Mapika. Cryptokraken974's full proof archive is a reference for the
arithmetic classification and kernel-certificate design. No original-discovery
claim is made. The finite-dimensional arithmetic proof attempts below use
Lean's ordinary proof-producing tactics, without an external solver oracle.

This assembled source is UNCHECKED. Its existence is not official acceptance;
the exact file must pass the original unchanged checker before publication.
-/

/- Begin credited component: recovered-billy-coverage-reduction.lean. -/


/-! Recover the multiplicities of positive Kaprekar gaps directly from a sorted
decimal digit histogram. Ranks start at zero at the outermost digit pair. -/
namespace KaprekarGapRanks
open Finset

private def ranks {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :=
  (univ.filter p).card

/-- A downward closed predicate holds exactly below its cardinality. -/
private theorem rank_iff {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (down : ∀ {i j}, i ≤ j → p j → p i) (i : Fin n) : p i ↔ i.val < ranks p := by
  constructor
  · intro hi
    have incl : Iic i ⊆ univ.filter p := fun j hj => mem_filter.mpr
      ⟨mem_univ _,down (mem_Iic.mp hj) hi⟩
    have size := card_le_card incl
    simpa [ranks,Fin.card_Iic] using size
  · intro lt
    by_contra hn
    have incl : univ.filter p ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge (fun hij => hn (down hij (mem_filter.mp hj).2)))
    have size := card_le_card incl
    change i.val < (univ.filter p).card at lt
    rw [Fin.card_Iio] at size
    omega

/-- The histogram of a digit word indexed from the least to the greatest digit. -/
private def histogram {n : ℕ} (x : Fin n → Fin 10) (j : Fin 10) : ℕ := ranks (fun i => x i = j)

/-- Number of outward ranks at which the high digit exceeds the low digit by at least d. -/
private def gapRanks {n : ℕ} (x : Fin n → Fin 10) (d : ℕ) :=
  ranks (fun i => d ≤ (x i.rev).val - (x i).val)

/-- Histogram version of the rank count, using the lower and upper digit tails. -/
private def threshold (h : Fin 10 → ℕ) (d : ℕ) :=
  (univ.filter (fun j : Fin 10 => j.val+d < 10)).sup (fun j =>
    min (∑ k ∈ univ.filter (fun k : Fin 10 => k ≤ j), h k)
        (∑ k ∈ univ.filter (fun k : Fin 10 => j.val+d ≤ k.val), h k))

private theorem sum_hist {n : ℕ} (x : Fin n → Fin 10) (t : Finset (Fin 10)) :
    ∑ k ∈ t, histogram x k = ranks (fun i => x i ∈ t) :=
  sum_card_fiberwise_eq_card_filter univ t x

theorem gapRanks_eq_threshold {n d : ℕ} (hd : 0 < d) (x : Fin n → Fin 10) (sx : Monotone x) :
    gapRanks x d = threshold (histogram x) d := by
  let P (i : Fin n) := d ≤ (x i.rev).val - (x i).val
  let A (j : Fin 10) (i : Fin n) := x i ≤ j
  let B (j : Fin 10) (i : Fin n) := j.val+d ≤ (x i.rev).val
  let J := univ.filter (fun j : Fin 10 => j.val+d<10)
  let T (j : Fin 10) := min (ranks (A j)) (ranks (B j))
  have revmono {i k : Fin n} (hik : i ≤ k) : (x k.rev).val ≤ (x i.rev).val :=
    sx (Fin.rev_le_rev.mpr hik)
  have pd {i k : Fin n} (hik : i ≤ k) (hk : P k) : P i := by
    have a : (x i).val ≤ (x k).val := sx hik
    have b := revmono hik
    dsimp [P] at *
    omega
  have ra (j : Fin 10) (i : Fin n) := rank_iff (A j)
    (fun {_ _} hik hk => (sx hik).trans hk) i
  have rb (j : Fin 10) (i : Fin n) := rank_iff (B j)
    (fun {_ _} hik hk => hk.trans (revmono hik)) i
  have rep : threshold (histogram x) d = J.sup T := by
    unfold threshold
    congr 1
    funext j
    simp only [sum_hist]
    change min _ _ = min (ranks (A j)) (ranks (B j))
    congr 1
    · simp [ranks,A]
    · simp only [mem_filter,mem_univ,true_and]
      exact card_equiv Fin.revPerm (by intro i; simp [B])
  rw [rep]
  change ranks P = J.sup T
  have rankN (p : Fin n → Prop) [DecidablePred p] : ranks p ≤ n := by
    simpa [ranks] using (card_le_card (filter_subset p (univ : Finset (Fin n))))
  apply Nat.le_antisymm
  · by_contra! small
    let i : Fin n := ⟨J.sup T,lt_of_lt_of_le small (rankN P)⟩
    have atI : P i := (rank_iff P pd i).2 small
    have hgap : (x i).val+d ≤ (x i.rev).val := by dsimp [P] at atI; omega
    have hj : x i ∈ J := mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt hgap (x i.rev).isLt⟩
    have lt : i.val < T (x i) := lt_min ((ra _ _).1 le_rfl) ((rb _ _).1 hgap)
    exact (Nat.not_lt_of_ge (le_sup (f:=T) hj)) lt
  · apply Finset.sup_le
    intro j hj
    by_contra! small
    have tn : T j ≤ n := le_trans (min_le_left _ _) (rankN (A j))
    let i : Fin n := ⟨ranks P,lt_of_lt_of_le small tn⟩
    have lt : i.val < min (ranks (A j)) (ranks (B j)) := small
    have lo : (x i).val ≤ j.val := (ra _ _).2 (lt_of_lt_of_le lt (min_le_left _ _))
    have hi := (rb j i).2 (lt_of_lt_of_le lt (min_le_right _ _))
    have atI : P i := by dsimp [B] at hi; dsimp [P]; omega
    exact Nat.lt_irrefl _ ((rank_iff P pd i).1 atI)

/-- Differencing two consecutive threshold counts gives the exact multiplicity. -/
theorem exact_multiplicity {n d : ℕ} (hd : 0 < d) (x : Fin n → Fin 10) (sx : Monotone x) :
    (univ.filter (fun i => (x (Fin.rev i)).val - (x i).val = d)).card =
      threshold (histogram x) d - threshold (histogram x) (d+1) := by
  rw [← gapRanks_eq_threshold hd x sx, ← gapRanks_eq_threshold (Nat.zero_lt_succ d) x sx]
  let g (i : Fin n) := (x i.rev).val - (x i).val
  let s := univ.filter (fun i => d ≤ g i)
  let t := univ.filter (fun i => d+1 ≤ g i)
  have sub : t ⊆ s := by intro i hi; exact mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hi).2; omega⟩
  have eq : univ.filter (fun i => g i = d) = s \ t := by
    ext i
    simp [s,t]
    omega
  change (univ.filter (fun i => g i = d)).card = s.card - t.card
  rw [eq,card_sdiff_of_subset sub]

private theorem count_ofFn {n : ℕ} (f : Fin n → ℕ) (d : ℕ) :
    (List.ofFn f).count d = ranks (fun i => f i = d) := by
  have u : (List.finRange n).toFinset = univ := by ext i; simp
  have h := (List.nodup_finRange n).card_eq_countP (P:=fun i => f i = d)
  rw [u] at h
  simpa [ranks,List.ofFn_eq_map,List.count_eq_countP,Function.comp_def,Bool.beq_eq_decide_eq] using h.symm

private def gaps (xs : List ℕ) := List.zipWith (fun a b : ℕ => b-a) xs xs.reverse

private theorem gaps_ofFn (xs : List ℕ) :
    gaps xs = List.ofFn (fun i : Fin xs.length => xs.get i.rev - xs.get i) := by
  apply List.ext_getElem
  · simp [gaps]
  · intro i hi hi'
    have e : xs.length-1-i = xs.length-(i+1) := by omega
    simp [gaps,List.getElem_reverse,Fin.rev,List.get_eq_getElem,e]

/-- The exact positive gap count of the literal outside-in pairing of a sorted
list is computed by two evaluations on its ordinary digit counts. -/
theorem list_gap_count (xs : List ℕ) (sorted : xs.Pairwise (· ≤ ·))
    (decimal : ∀ a ∈ xs, a < 10) {d : ℕ} (hd : 0 < d) :
    (gaps xs).count d = threshold (fun j => xs.count j.val) d -
      threshold (fun j => xs.count j.val) (d+1) := by
  let x (i : Fin xs.length) : Fin 10 := ⟨xs.get i,decimal _ (List.get_mem xs i)⟩
  have mono : Monotone x := fun _ _ h => sorted.rel_get_of_le h
  have hhist : histogram x = fun j => xs.count j.val := by
    funext j
    have eq := count_ofFn xs.get j.val
    rw [List.ofFn_get] at eq
    simpa [histogram,x,ranks,Fin.ext_iff] using eq.symm
  rw [gaps_ofFn,count_ofFn,← hhist]
  exact exact_multiplicity hd x mono

private abbrev Pair := ℕ × ℕ
private def pairGap (p : Pair) := p.2-p.1
private def pairedInput (ps : List Pair) (z c : ℕ) :=
  ps.map Prod.fst ++ (List.replicate z c ++ ps.reverse.map Prod.snd)

private theorem zip_pairs (ps : List Pair) (f : ℕ → ℕ → ℕ) :
    List.zipWith f (ps.map Prod.fst) (ps.map Prod.snd) =
      ps.map (fun p => f p.1 p.2) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

private theorem zip_reversed_pairs (ps : List Pair) (legal : ∀ p ∈ ps, p.1 < p.2) :
    List.zipWith (fun a b : ℕ => b-a) (ps.map Prod.snd) (ps.map Prod.fst) =
      List.replicate ps.length 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := legal p (by simp)
    simp [Nat.sub_eq_zero_of_le hp.le,ih (fun t ht => legal t (by simp [ht])), List.replicate_succ]

private theorem zip_center (z c : ℕ) :
    List.zipWith (fun a b : ℕ => b-a) (List.replicate z c) (List.replicate z c) =
      List.replicate z 0 := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ]

/-- All positive pair multiplicities in the registered column subtraction
model follow directly from the input histogram, independently of width. -/
theorem column_multiplicity (ps : List Pair) (z c : ℕ)
    (legal : ∀ p ∈ ps, p.1<p.2 ∧ p.2<10) (hc : c<10)
    (sorted : (pairedInput ps z c).Pairwise (· ≤ ·)) {d : ℕ} (hd : 0<d) :
    (ps.map pairGap).count d =
      threshold (fun j => (pairedInput ps z c).count j.val) d -
      threshold (fun j => (pairedInput ps z c).count j.val) (d+1) := by
  have bounds : ∀ a ∈ pairedInput ps z c, a<10 := by
    intro a ha
    simp only [pairedInput,List.mem_append,List.mem_map,List.mem_replicate,List.mem_reverse] at ha
    rcases ha with ⟨p,hp,rfl⟩ | ⟨_,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (legal p hp).1.trans (legal p hp).2
    · exact hc
    · exact (legal p hp).2
  have rev : (pairedInput ps z c).reverse =
      ps.map Prod.snd ++ (List.replicate z c ++ ps.reverse.map Prod.fst) := by
    simp [pairedInput,List.map_reverse,List.append_assoc]
  have form : gaps (pairedInput ps z c) =
      ps.map pairGap ++ (List.replicate z 0 ++ List.replicate ps.length 0) := by
    unfold gaps
    rw [rev]
    unfold pairedInput
    rw [List.zipWith_append (by simp), List.zipWith_append (by simp), zip_center,zip_pairs,
      zip_reversed_pairs _ (fun p hp => (legal p (by simpa using hp)).1)]
    simp [pairGap]
  have h := list_gap_count _ sorted bounds hd
  rw [form] at h
  simpa [List.count_append,List.count_replicate, Nat.ne_of_gt hd,Ne.symm (Nat.ne_of_gt hd)] using h

/-- The number of strictly positive column gaps equal to d. -/
private def multiplicity (h : Fin 10 → ℕ) (d : ℕ) :=
  if d=0 then 0 else threshold h d - threshold h (d+1)

private theorem reflected_count (ps : List Pair)
    (legal : ∀ p ∈ ps, pairGap p ≤ 9) (i : ℕ) (hi : i ≤ 9) :
    (ps.map (fun p => 9-pairGap p)).count i = (ps.map pairGap).count (9-i) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := legal p (by simp)
    have hh := ih (fun t ht => legal t (by simp [ht]))
    have e : 9-pairGap p = i ↔ pairGap p = 9-i := by omega
    by_cases eq : 9-pairGap p = i
    · have inv : 9-(9-i) = i := by omega
      simp [e.mp eq,inv,hh]
    · simp [eq,mt e.mpr eq,hh]

/-- A full-width step expressed entirely by the width and the two histograms.
L and H must be the least and greatest positive gaps that actually occur. -/
private def arithmeticStep (n : ℕ) (h k : Fin 10 → ℕ) : Prop :=
  let e := multiplicity h
  let z := n - 2 * ∑ j ∈ range 10, e j
  let ind (i j : ℕ) : ℤ := if j=i then 1 else 0
  ∃ L H : ℕ, 0<e L ∧ 0<e H ∧ (∀ d, 0<e d → L≤d ∧ d≤H) ∧
    ∀ i : Fin 10, (k i : ℤ) = (e i.val : ℤ) + (e (9-i.val) : ℤ) +
      (if i.val=9 then (z : ℤ) else 0) + (ind i.val (10-H) - ind i.val (9-H) +
      ind i.val (L-1) - ind i.val L)

open OMA.S_oeis_a164735 in
theorem full_width_step (x : ℕ) (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length) :
    arithmeticStep (Nat.digits 10 x).length (fun j => (Nat.digits 10 x).count j.val)
      (fun j => (Nat.digits 10 (kaprekar x)).count j.val) := by
  obtain ⟨ps,z,c,legal,hn,hc,hin,hout⟩ := KaprekarHistogram.digit_word_of_width x nz width
  change (Nat.digits 10 x).insertionSort (· ≤ ·) = pairedInput ps z c at hin
  have sorted := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hin] at sorted
  let h (j : Fin 10) := (Nat.digits 10 x).count j.val
  let g := ps.map pairGap
  have input : (fun j : Fin 10 => (pairedInput ps z c).count j.val) = h := by
    funext j
    rw [← hin]
    exact (List.perm_insertionSort (· ≤ ·) _).count_eq _
  have gd (p : Pair) (hp : p ∈ ps) : 0<pairGap p ∧ pairGap p≤9 := by
    have he := legal p hp
    dsimp [pairGap]
    omega
  have cm (d : ℕ) : g.count d = multiplicity h d := by
    by_cases hd : d=0
    · subst d
      have no0 : 0 ∉ g := by
        rintro hm
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
        have := (gd p hp).1
        omega
      simpa [multiplicity] using List.count_eq_zero_of_not_mem no0
    · have he := column_multiplicity ps z c legal hc sorted (Nat.pos_of_ne_zero hd)
      rw [input] at he
      simpa [multiplicity, hd,g] using he
  have middle : (Nat.digits 10 x).length - 2*∑ j ∈ range 10, multiplicity h j = z := by
    have cc := Multiset.sum_count_eq_card (s:=range 10) (m:=(g : Multiset ℕ)) (by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (show j ∈ g from hj)
      exact mem_range.mpr (by have := (gd p hp).2; omega))
    simp only [Multiset.coe_count,Multiset.coe_card] at cc
    simp_rw [← cm]
    rw [cc]
    have len := congrArg List.length hin
    simp [pairedInput] at len
    simp [g]
    omega
  have order : g.Pairwise (· ≥ ·) := by
    have lo := (List.pairwise_append.mp sorted).1
    have hi := (List.pairwise_append.mp (List.pairwise_append.mp sorted).2.1).2.1
    rw [List.map_reverse,List.pairwise_reverse,List.pairwise_map] at hi
    rw [List.pairwise_map] at lo
    exact List.pairwise_map.mpr (lo.imp₂ (fun a b hl hu => by dsimp [pairGap]; omega) hi)
  have gne : g≠[] := by simpa [g] using hn
  let L := g.getLast gne
  let H := g.head gne
  have last : L=pairGap (ps.getLast hn) := by simp [L,g,List.getLast_map]
  have head : H=pairGap (ps.head hn) := by simp [H,g,List.head_map]
  refine ⟨L,H,?_,?_,?_,?_⟩
  · rw [← cm]; exact List.count_pos_iff.mpr (List.getLast_mem gne)
  · rw [← cm]; exact List.count_pos_iff.mpr (List.head_mem gne)
  · intro d hd
    have hm := List.count_pos_iff.mp ((cm d).symm ▸ hd)
    exact ⟨order.rel_getLast hm,order.rel_head hm⟩
  · intro i
    let ind (a b : ℕ) : ℤ := if b=a then 1 else 0
    have id := KaprekarHistogram.word_histogram ps z i.val hn
    change ((_ : List ℕ).count i.val : ℤ) = (g.count i.val : ℤ) +
      ((ps.map (fun p => 9-pairGap p)).count i.val : ℤ) + (if i.val=9 then (z:ℤ) else 0) +
      (ind i.val (10-pairGap (ps.head hn)) - ind i.val (9-pairGap (ps.head hn)) +
       ind i.val (pairGap (ps.getLast hn)-1) - ind i.val (pairGap (ps.getLast hn))) at id
    rw [← hout,reflected_count ps (fun p hp => (gd p hp).2) _ (by omega : i.val ≤ 9)] at id
    change ((Nat.digits 10 (kaprekar x)).count i.val : ℤ) = (multiplicity h i.val : ℤ) +
      (multiplicity h (9-i.val) : ℤ) +
      (if i.val=9 then (((Nat.digits 10 x).length - 2*∑ j ∈ range 10, multiplicity h j : ℕ) : ℤ) else 0) +
      (ind i.val (10-H) - ind i.val (9-H) + ind i.val (L-1) - ind i.val L)
    rw [middle,head,last,← cm,← cm]
    exact id

end KaprekarGapRanks


/-! A full-width decimal step with two or more output zeroes can only lose
zeroes. Equality forces the outer and inner borrows to cancel exactly. -/
namespace KaprekarZeroBound
open OMA.S_oeis_a164735
private abbrev Pair := ℕ × ℕ
private def gap (p : Pair) := p.2-p.1
private def asc (ps : List Pair) (z c : ℕ) :=
  ps.map Prod.fst ++ (List.replicate z c ++ ps.reverse.map Prod.snd)
private def neg : List Pair → List ℕ
  | [] => []
  | p::ps => (10-gap p)::ps.map (fun t => 9-gap t)
private def pos : List Pair → List ℕ
  | [] => []
  | p::ps => (gap p-1)::ps.map gap
private def word (ps : List Pair) (z : ℕ) := neg ps ++ (List.replicate z 9 ++ pos ps.reverse)

private theorem gapBound {ps : List Pair} {z c : ℕ} (hn : ps≠[])
    (hs : (asc ps z c).Pairwise (· ≤ ·)) (t : Pair) (ht : t∈ps) :
    gap t ≤ gap (ps.head hn) := by
  obtain ⟨p,qs,rfl⟩ := List.exists_cons_of_ne_nil hn
  rcases List.mem_cons.mp ht with rfl | ht
  · rfl
  · have hl := (List.pairwise_append.mp hs).1
    have hh := (List.pairwise_append.mp (List.pairwise_append.mp hs).2.1).2.1
    change (p.1 :: qs.map Prod.fst).Pairwise (· ≤ ·) at hl
    have l := (List.pairwise_cons.mp hl).1 _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil] at hh
    have u := (List.pairwise_append.mp hh).2.2 _ (List.mem_map.mpr ⟨t,by simpa using ht,rfl⟩) p.2 (by simp)
    change t.2-t.1 ≤ p.2-p.1
    omega

private theorem nine_bound (ps : List Pair) (legal : ∀ t ∈ ps, t.1 < t.2 ∧ t.2 < 10) :
    (ps.map gap).count 9 ≤ (ps.map Prod.fst).count 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := legal p (by simp)
    have h := ih (fun t ht => legal t (by simp [ht]))
    by_cases he : gap p = 9
    · have hz : p.1 = 0 := by unfold gap at he; omega
      simp [he,hz,h]
    · simp [List.count_cons,he,beq_iff_eq]
      omega

private theorem edge {ps : List Pair} {z c : ℕ} (hn : ps ≠ [])
    (legal : ∀ t ∈ ps, t.1<t.2 ∧ t.2<10) (hs : (asc ps z c).Pairwise (· ≤ ·))
    (big : 1 < (word ps z).count 0) :
    (word ps z).count 0 ≤ (asc ps z c).count 0 ∧
    ((word ps z).count 0 = (asc ps z c).count 0 → ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
      (word ps z).count (9-i) = (word ps z).count i) := by
  let H := gap (ps.head hn)
  let L := gap (ps.getLast hn)
  have hp := legal (ps.head hn) (List.head_mem hn)
  have hq := legal (ps.getLast hn) (List.getLast_mem hn)
  have hH : 1≤H ∧ H≤9 := by dsimp [H,gap]; omega
  have hL : 1≤L ∧ L≤9 := by dsimp [L,gap]; omega
  have no0 : 0 ∉ ps.map gap := by
    intro hm
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hm
    have := legal t ht
    unfold gap at e
    omega
  have reflc : (ps.map (fun t => 9-gap t)).count 0 = (ps.map gap).count 9 := by
    clear * - legal
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := legal p (by simp)
      have ht := ih (fun t hm => legal t (by simp [hm]))
      have h9 : gap p ≤ 9 := by dsimp [gap]; omega
      by_cases e : gap p = 9
      · simp [e,ht]
      · have u : 9-gap p ≠ 0 := by omega
        simp [e,u,ht]
  have hist := KaprekarHistogram.word_histogram ps z 0 hn
  change ((word ps z).count 0 : ℤ) = ((ps.map gap).count 0 : ℤ) +
    ((ps.map (fun t => 9-gap t)).count 0 : ℤ) + (if (0:ℕ)=9 then (z:ℤ) else 0) +
    ((if 10-H=0 then (1:ℤ) else 0) - (if 9-H=0 then 1 else 0) +
     (if L-1=0 then 1 else 0) - (if L=0 then 1 else 0)) at hist
  rw [List.count_eq_zero_of_not_mem no0,reflc] at hist
  have nH : 10-H≠0 := by omega
  have nL : L≠0 := by omega
  simp only [if_neg (by decide : ¬ (0:ℕ)=9),if_neg nH,if_neg nL,Nat.cast_zero,zero_add,add_zero,sub_zero] at hist
  have h9 : 0 < (ps.map gap).count 9 := by split_ifs at hist <;> omega
  obtain ⟨t,ht,et⟩ := List.mem_map.mp (List.count_pos_iff.mp h9)
  have bound := gapBound hn hs t ht
  have hmax : H=9 := by change gap t ≤ H at bound; omega
  have nb := nine_bound ps legal
  have le : (ps.map Prod.fst).count 0 ≤ (asc ps z c).count 0 := by simp [asc]
  rw [hmax] at hist
  norm_num at hist
  refine ⟨by split_ifs at hist <;> omega, ?_⟩
  intro same i hi hi'
  have hmin : L=1 := by split_ifs at hist <;> omega
  have diff := KaprekarHistogram.interior_differences ps z hn legal i hi hi'
  let f (x : ℕ) (j : ℕ) : ℤ := if j=x then 1 else 0
  let corr (x : ℕ) := f x (10-H) - f x (9-H) + f x (L-1) - f x L
  change ((word ps z).count (9-i) : ℤ) - (word ps z).count i = corr (9-i) - corr i at diff
  simp [corr,hmax,hmin] at diff
  omega

private def zeros (x : ℕ) := (Nat.digits 10 x).count 0

theorem zero_edge {x : ℕ} (nz : kaprekar x ≠ 0)
    (width : (Nat.digits 10 (kaprekar x)).length = (Nat.digits 10 x).length)
    (large : 1 < zeros (kaprekar x)) :
    zeros (kaprekar x) ≤ zeros x ∧ (zeros (kaprekar x) = zeros x →
      ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
      (Nat.digits 10 (kaprekar x)).count (9-i)=(Nat.digits 10 (kaprekar x)).count i) := by
  obtain ⟨ps,z,c,legal,hn,_,hin,hout⟩ := KaprekarHistogram.digit_word_of_width x nz width
  change (Nat.digits 10 x).insertionSort (· ≤ ·) = asc ps z c at hin
  change Nat.digits 10 (kaprekar x) = word ps z at hout
  have hs := List.pairwise_insertionSort (· ≤ ·) (Nat.digits 10 x)
  rw [hin] at hs
  have cnt : (asc ps z c).count 0 = zeros x := by
    rw [← hin]
    exact (List.perm_insertionSort (· ≤ ·) _).count_eq _
  have result := edge hn legal hs (by simpa [zeros,hout] using large)
  simpa only [← hout,cnt,zeros] using result

private def balanced (x : ℕ) := ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
  (Nat.digits 10 x).count (9-i) = (Nat.digits 10 x).count i

private theorem edge_of_width {x y : ℕ} (h : kaprekar x = y)
    (w : numDigits y = numDigits x) (large : 1 < zeros y) :
    zeros y ≤ zeros x ∧ (zeros y = zeros x → balanced y) := by
  subst y
  have nz : kaprekar x ≠ 0 := by
    intro e
    simp [zeros,e] at large
  have nx : x ≠ 0 := by rintro rfl; exact nz rfl
  exact zero_edge nz (by simpa [numDigits,nz,nx] using w) large

/-- At every vertex of an unbalanced full-width three-cycle, digit 0 occurs
at most once. The unbalanced vertex may be at any location in the orbit. -/
theorem few_zeroes {x y z : ℕ}
    (hxy : kaprekar x=y) (hyz : kaprekar y=z) (hzx : kaprekar z=x)
    (wxy : numDigits y=numDigits x) (wyz : numDigits z=numDigits y)
    (unbalanced : ¬ balanced x) : zeros x ≤ 1 ∧ zeros y ≤ 1 ∧ zeros z ≤ 1 := by
  have wzx := (wyz.trans wxy).symm
  have hx : zeros x ≤ 1 := by
    by_contra! big
    have zx := edge_of_width hzx wzx big
    have yz := edge_of_width hyz wyz (by omega : 1 < zeros z)
    have xy := edge_of_width hxy wxy (by omega : 1 < zeros y)
    exact unbalanced (zx.2 (by omega))
  have hy : zeros y ≤ 1 := by
    by_contra! big
    have := (edge_of_width hxy wxy big).1
    omega
  refine ⟨hx,hy,?_⟩
  by_contra! big
  have := (edge_of_width hyz wyz big).1
  omega

private abbrev Hist := Fin 10 → ℕ
private def raw (h : Hist) :=
  let xs := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
  Nat.ofDigits 10 xs - Nat.ofDigits 10 xs.reverse
private def hist (x : ℕ) (i : Fin 10) := (Nat.digits 10 x).count i.val
private def step (h : Hist) := hist (raw h)

/-- The zero bound in the raw histogram variables of the registered problem. -/
theorem histogram_zero_bound {h : Hist} {n : ℕ}
    (period : step (step (step h)) = h)
    (wx : numDigits (raw (step (step h))) = n) (wy : numDigits (raw h) = n)
    (wz : numDigits (raw (step h)) = n)
    (unequal : ¬(h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5)) :
    h 0 ≤ 1 ∧ step h 0 ≤ 1 ∧ step (step h) 0 ≤ 1 := by
  let x := raw (step (step h))
  let y := raw h
  let z := raw (step h)
  have hx : hist x = h := period
  have k (a : ℕ) : raw (hist a) = kaprekar a := KaprekarHistogram.out_hist a
  have xy : kaprekar x=y := by rw [← k,hx]
  have yz : kaprekar y=z := (k _).symm
  have zx : kaprekar z=x := (k _).symm
  have b : ¬ balanced x := by
    intro bal
    apply unequal
    rw [← hx]
    exact ⟨(bal 1 (by decide) (by decide)).symm, (bal 2 (by decide) (by decide)).symm,
      (bal 3 (by decide) (by decide)).symm,(bal 4 (by decide) (by decide)).symm⟩
  have three := few_zeroes xy yz zx (wy.trans wx.symm) (wz.trans wy.symm) b
  exact ⟨(congrFun hx 0) ▸ three.1, three.2⟩

end KaprekarZeroBound

namespace OMA.R_oeis_a164735_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a164735

private abbrev Hist := Fin 10 → ℕ
private def raw (h : Hist) :=
  let ds := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
  Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse
private def hist (x : ℕ) (i : Fin 10) := (Nat.digits 10 x).count i.val
private def step (h : Hist) := hist (raw h)

private theorem digit_sum (x : ℕ) : ∑ i, hist x i = (Nat.digits 10 x).length := by
  unfold hist
  rw [Fin.sum_univ_eq_sum_range (fun i => (Nat.digits 10 x).count i) 10]
  simpa only [Multiset.coe_count,Multiset.coe_card] using Multiset.sum_count_eq_card (s:=range 10) (m:=(Nat.digits 10 x : Multiset ℕ))
    (fun a ha => mem_range.mpr (Nat.digits_lt_base (by decide) (show a ∈ Nat.digits 10 x from ha)))

/-- None of the three states of an unbalanced arithmetic cycle contains a nine. -/
def H1 : Prop := ∀ n : ℕ,
  let K (h : Fin 10 → ℕ) (d : ℕ) := (univ.filter (fun j : Fin 10 => j.val+d<10)).sup
    (fun j => min (∑ k ∈ univ.filter (fun k : Fin 10 => k≤j), h k)
      (∑ k ∈ univ.filter (fun k : Fin 10 => j.val+d≤k.val), h k))
  let E (h : Fin 10 → ℕ) (d : ℕ) := if d=0 then 0 else K h d - K h (d+1)
  let I (i j : ℕ) : ℤ := if j=i then 1 else 0
  let edge (h k : Fin 10 → ℕ) :=
    ∃ L H : ℕ, 0<E h L ∧ 0<E h H ∧ (∀ d, 0<E h d → L≤d ∧ d≤H) ∧
      ∀ i : Fin 10, (k i : ℤ) = (E h i.val : ℤ) + (E h (9-i.val) : ℤ) +
        (if i.val=9 then ((n-2*∑ j ∈ range 10, E h j : ℕ) : ℤ) else 0) +
        (I i.val (10-H) - I i.val (9-H) + I i.val (L-1) - I i.val L)
  ∀ h k l : Fin 10 → ℕ,
    (∑ j, h j)=n → (∑ j, k j)=n → (∑ j, l j)=n →
    h 0≤1 → k 0≤1 → l 0≤1 → edge h k → edge k l → edge l h → k≠h →
    ¬(h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5) →
    h 9=0 ∧ k 9=0 ∧ l 9=0

/-- Classify the arithmetic cycles supported on digits zero through eight. -/
def H2 : Prop := ∀ n : ℕ,
  let K (h : Fin 10 → ℕ) (d : ℕ) := (univ.filter (fun j : Fin 10 => j.val+d<10)).sup
    (fun j => min (∑ k ∈ univ.filter (fun k : Fin 10 => k≤j), h k)
      (∑ k ∈ univ.filter (fun k : Fin 10 => j.val+d≤k.val), h k))
  let E (h : Fin 10 → ℕ) (d : ℕ) := if d=0 then 0 else K h d - K h (d+1)
  let I (i j : ℕ) : ℤ := if j=i then 1 else 0
  let edge (h k : Fin 10 → ℕ) :=
    ∃ L H : ℕ, 0<E h L ∧ 0<E h H ∧ (∀ d, 0<E h d → L≤d ∧ d≤H) ∧
      ∀ i : Fin 10, (k i : ℤ) = (E h i.val : ℤ) + (E h (9-i.val) : ℤ) +
        (if i.val=9 then ((n-2*∑ j ∈ range 10, E h j : ℕ) : ℤ) else 0) +
        (I i.val (10-H) - I i.val (9-H) + I i.val (L-1) - I i.val L)
  ∀ h k l : Fin 10 → ℕ,
    (∑ j, h j)=n → (∑ j, k j)=n → (∑ j, l j)=n →
    h 0≤1 → k 0≤1 → l 0≤1 → edge h k → edge k l → edge l h → k≠h →
    ¬(h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5) →
    h 9=0 → k 9=0 → l 9=0 → ∃ a b c : ℕ,
      h=![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0] ∨
      h=![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0] ∨
      h=![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]

theorem main : H1 → H2 → OMA.R_oeis_a164735_R1_H2_R1.H1 := by
  intro noNine classify n
  dsimp only
  intro h live ub
  change step (step (step h))=h ∧ step h≠h ∧ numDigits (raw (step (step h)))=n ∧
    numDigits (raw h)=n ∧ numDigits (raw (step h))=n at live
  obtain ⟨per,ne,w0,w1,w2⟩ := live
  let x := raw (step (step h))
  let y := raw h
  let z := raw (step h)
  have hx : hist x=h := per
  have k (a : ℕ) : raw (hist a) = kaprekar a := KaprekarHistogram.out_hist a
  have xy : kaprekar x=y := by rw [← k,hx]
  have yz : kaprekar y=z := (k _).symm
  have zx : kaprekar z=x := (k _).symm
  have nx : x≠0 := by
    intro ex
    have ey : y=0 := by rw [← xy,ex]; rfl
    apply ne
    change hist y = h
    rw [ey,← hx,ex]
  have nz : z≠0 := by intro ez; apply nx; rw [← zx,ez]; rfl
  have ny : y≠0 := by intro ey; apply nz; rw [← yz,ey]; rfl
  change numDigits x=n at w0
  change numDigits y=n at w1
  change numDigits z=n at w2
  simp only [numDigits,if_neg nx,if_neg ny,if_neg nz] at w0 w1 w2
  have edge {a b : ℕ} (kab : kaprekar a=b) (nb : b≠0)
      (wa : (Nat.digits 10 a).length=n) (wb : (Nat.digits 10 b).length=n) :
      KaprekarGapRanks.arithmeticStep n (hist a) (hist b) := by
    subst b
    rw [← wa]
    exact KaprekarGapRanks.full_width_step a nb (wb.trans wa.symm)
  have ab := edge xy ny w0 w1
  have bc := edge yz nz w1 w2
  have ca := edge zx nx w2 w0
  have sh : (∑ j, hist x j)=n := (digit_sum x).trans w0
  have sk := (digit_sum y).trans w1
  have sl := (digit_sum z).trans w2
  have zeros := KaprekarZeroBound.histogram_zero_bound per
    (by simpa [numDigits,nx] using w0 : numDigits x=n)
    (by simpa [numDigits,ny] using w1 : numDigits y=n)
    (by simpa [numDigits,nz] using w2 : numDigits z=n) ub
  rw [hx] at ab ca sh
  have hn := noNine n h (hist y) (hist z) sh sk sl zeros.1 zeros.2.1 zeros.2.2 ab bc ca ne ub
  obtain ⟨a,b,c,hp⟩ := classify n h (hist y) (hist z) sh sk sl zeros.1 zeros.2.1 zeros.2.2
    ab bc ca ne ub hn.1 hn.2.1 hn.2.2
  refine ⟨a,b,c,?_,hp⟩
  rcases hp with hp | hp | hp <;> rw [hp] at sh <;>
    simp [Fin.sum_univ_succ,Fin.isValue] at sh <;> omega
end OMA.R_oeis_a164735_R1_H2_R1_H1_R1
/- End component: recovered-billy-coverage-reduction.lean. -/

/- Begin credited component: ThresholdAdapter.lean. -/

/-!
Shared exact arithmetic adapter for the recovered A164735 coverage bridge by
Billy Lubanski. The definitions below reproduce its finite threshold K,
truncated differences E, center count, and endpoint correction without adding
full-width or support hypotheses. This file is a research draft awaiting the
pinned Lean compiler; it is not an official checker receipt.
-/

namespace MathFleetW11.KaprekarThresholdAdapter
open Finset

def K (h : Fin 10 → ℕ) (d : ℕ) : ℕ :=
  (univ.filter (fun j : Fin 10 => j.val+d<10)).sup
    (fun j => min (∑ k ∈ univ.filter (fun k : Fin 10 => k≤j), h k)
      (∑ k ∈ univ.filter (fun k : Fin 10 => j.val+d≤k.val), h k))

def E (h : Fin 10 → ℕ) (d : ℕ) : ℕ := if d=0 then 0 else K h d-K h (d+1)

def Z (n : ℕ) (h : Fin 10 → ℕ) : ℕ := n-2*∑ j ∈ range 10, E h j

def I (i j : ℕ) : ℤ := if j=i then 1 else 0

def Output (n : ℕ) (h k : Fin 10 → ℕ) (L H : ℕ) : Prop :=
  ∀ i : Fin 10, (k i : ℤ) = (E h i.val : ℤ)+(E h (9-i.val) : ℤ)+
    (if i.val=9 then (Z n h : ℤ) else 0)+
    (I i.val (10-H)-I i.val (9-H)+I i.val (L-1)-I i.val L)

def Edge (n : ℕ) (h k : Fin 10 → ℕ) : Prop :=
  ∃ L H : ℕ, 0<E h L ∧ 0<E h H ∧
    (∀ d, 0<E h d → L≤d ∧ d≤H) ∧ Output n h k L H

theorem univ_fin10 : (univ : Finset (Fin 10))={0,1,2,3,4,5,6,7,8,9} := by
  decide

theorem K_zero_of_ge (h : Fin 10 → ℕ) {d : ℕ} (hd : 10≤d) : K h d=0 := by
  have he : (univ.filter (fun j : Fin 10 => j.val+d<10))=∅ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    omega
  simp only [K, he, sup_empty, bot_eq_zero]

theorem E_zero (h : Fin 10 → ℕ) : E h 0=0 := by simp [E]

theorem E_zero_of_ge (h : Fin 10 → ℕ) {d : ℕ} (hd : 10≤d) : E h d=0 := by
  have hn : d≠0 := by omega
  simp [E, hn, K_zero_of_ge h hd]

theorem positive_E_bounds (h : Fin 10 → ℕ) {d : ℕ} (hd : 0<E h d) :
    1≤d ∧ d≤9 := by
  have hn : d≠0 := by intro h0; subst d; simpa [E] using hd
  have ht : d<10 := by
    by_contra h10
    have hz := E_zero_of_ge h (by omega : 10≤d)
    omega
  omega

theorem cast_sub_max (a b : ℕ) : ((a-b : ℕ) : ℤ)=max ((a : ℤ)-b) 0 := by
  by_cases hab : b≤a
  · rw [Nat.cast_sub hab, max_eq_left (by omega)]
  · have hab' : a≤b := by omega
    rw [Nat.sub_eq_zero_of_le hab', Nat.cast_zero, max_eq_right (by omega)]

theorem cast_E (h : Fin 10 → ℕ) {d : ℕ} (hd : d≠0) :
    (E h d : ℤ)=max ((K h d : ℤ)-(K h (d+1) : ℤ)) 0 := by
  simp only [E, if_neg hd, cast_sub_max]

theorem cast_indicator (i j : ℕ) :
    I i j=(if (j : ℤ)=(i : ℤ) then 1 else 0) := by
  simp [I]

theorem cast_correction (L H i : ℕ) (hl : 1≤L) (hh : H≤9) :
    I i (10-H)-I i (9-H)+I i (L-1)-I i L =
      (if (10 : ℤ)-(H : ℤ)=(i : ℤ) then 1 else 0)-
      (if (9 : ℤ)-(H : ℤ)=(i : ℤ) then 1 else 0)+
      (if (L : ℤ)-1=(i : ℤ) then 1 else 0)-
      (if (L : ℤ)=(i : ℤ) then 1 else 0) := by
  simp only [cast_indicator, Nat.cast_sub (show H≤10 by omega),
    Nat.cast_sub hh, Nat.cast_sub hl, Nat.cast_ofNat, Nat.cast_one]

theorem output_cast (n : ℕ) (h k : Fin 10 → ℕ) (L H : ℕ)
    (hl : 1≤L) (hh : H≤9) (ho : Output n h k L H) (i : Fin 10) :
    (k i : ℤ) = (E h i.val : ℤ)+(E h (9-i.val) : ℤ)+
      (if i.val=9 then (Z n h : ℤ) else 0)+
      ((if (10 : ℤ)-(H : ℤ)=(i.val : ℤ) then 1 else 0)-
       (if (9 : ℤ)-(H : ℤ)=(i.val : ℤ) then 1 else 0)+
       (if (L : ℤ)-1=(i.val : ℤ) then 1 else 0)-
       (if (L : ℤ)=(i.val : ℤ) then 1 else 0)) := by
  rw [ho i, cast_correction L H i.val hl hh]

theorem nat_sup_eq_max (a b : ℕ) : (a ⊔ b : ℕ)=max a b := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K1 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 1 : ℤ) = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((0 : ℤ) + (h 0 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((0 : ℤ) + (h 0 : ℤ))=((h 1 : ℤ) + ((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))))) := by omega
  have tail1 : (n : ℤ)-(((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))=((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))))) := by omega
  have tail2 : (n : ℤ)-((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))=((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))) := by omega
  have tail3 : (n : ℤ)-(((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))=((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by omega
  have tail4 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail5 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail6 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail7 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail8 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 1=(max (min (h 0) ((h 1 + (h 2 + (h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9)))))))))) (max (min ((h 0 + h 1)) ((h 2 + (h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))))) (max (min ((h 0 + (h 1 + h 2))) ((h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9)))))))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + h 5)))))) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + h 6))))))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + (h 6 + h 7)))))))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + (h 6 + (h 7 + h 8))))))))) (h 9)))))))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4, tail5, tail6, tail7, tail8]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 1 : ℤ) + ((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K2 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 2 : ℤ) = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-(((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))=((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))))) := by omega
  have tail1 : (n : ℤ)-((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))=((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))) := by omega
  have tail2 : (n : ℤ)-(((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))=((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by omega
  have tail3 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail4 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail5 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail6 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail7 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 2=(max (min (h 0) ((h 2 + (h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))))) (max (min ((h 0 + h 1)) ((h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9)))))))) (max (min ((h 0 + (h 1 + h 2))) ((h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + h 5)))))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + h 6))))))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + (h 6 + h 7)))))))) (h 9))))))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4, tail5, tail6, tail7]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 2 : ℤ) + ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K3 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 3 : ℤ) = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))=((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))) := by omega
  have tail1 : (n : ℤ)-(((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))=((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by omega
  have tail2 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail3 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail4 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail5 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail6 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 3=(max (min (h 0) ((h 3 + (h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9)))))))) (max (min ((h 0 + h 1)) ((h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))) (max (min ((h 0 + (h 1 + h 2))) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + h 5)))))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + (h 5 + h 6))))))) (h 9)))))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4, tail5, tail6]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 3 : ℤ) + ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K4 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 4 : ℤ) = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-(((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))=((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by omega
  have tail1 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail2 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail3 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail4 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail5 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 4=(max (min (h 0) ((h 4 + (h 5 + (h 6 + (h 7 + (h 8 + h 9))))))) (max (min ((h 0 + h 1)) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + (h 1 + h 2))) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + (h 4 + h 5)))))) (h 9))))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4, tail5]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 4 : ℤ) + ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K5 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 5 : ℤ) = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))=((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by omega
  have tail1 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail2 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail3 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail4 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 5=(max (min (h 0) ((h 5 + (h 6 + (h 7 + (h 8 + h 9)))))) (max (min ((h 0 + h 1)) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + (h 1 + h 2))) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + (h 2 + h 3)))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + (h 3 + h 4))))) (h 9)))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3, tail4]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 5 : ℤ) + ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K6 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 6 : ℤ) = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-(((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))=((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by omega
  have tail1 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail2 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail3 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 6=(max (min (h 0) ((h 6 + (h 7 + (h 8 + h 9))))) (max (min ((h 0 + h 1)) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + (h 1 + h 2))) ((h 8 + h 9))) (min ((h 0 + (h 1 + (h 2 + h 3)))) (h 9))))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2, tail3]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 6 : ℤ) + ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ)))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K7 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 7 : ℤ) = (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))=((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by omega
  have tail1 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail2 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 7=(max (min (h 0) ((h 7 + (h 8 + h 9)))) (max (min ((h 0 + h 1)) ((h 8 + h 9))) (min ((h 0 + (h 1 + h 2))) (h 9)))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1, tail2]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 7 : ℤ) + ((h 8 : ℤ) + (h 9 : ℤ))) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K8 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 8 : ℤ) = (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-(((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))=((h 8 : ℤ) + (h 9 : ℤ)) := by omega
  have tail1 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 8=(max (min (h 0) ((h 8 + h 9))) (min ((h 0 + h 1)) (h 9))) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0, tail1]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) ((h 8 : ℤ) + (h 9 : ℤ)) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K9 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((K h 9 : ℤ) = (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)))))) := by
  have hsum : n=h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw.symm
  have tail0 : (n : ℤ)-((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))=(h 9 : ℤ) := by omega
  have expand : K h 9=(min (h 0) (h 9)) := by
    norm_num [K, univ_fin10, filter_insert, filter_empty, sup_insert, sup_empty,
      nat_sup_eq_max, add_assoc]
  rw [expand, tail0]
  simp only [Nat.cast_max, Nat.cast_min, Nat.cast_add, zero_add, add_assoc]
  have nonneg : (0 : ℤ)≤min (h 0 : ℤ) (h 9 : ℤ) := by positivity
  rw [max_eq_right nonneg] <;> simp only [max_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem cast_K10 (n : ℕ) (h : Fin 10 → ℕ) (hw : (∑ j, h j)=n) :
    ((0 : ℤ) = (K h 10 : ℤ)) := by
  simp [K_zero_of_ge h (show 10≤10 by decide)]

structure PhaseFacts (n : ℕ) (h k : Fin 10 → ℕ) (L H : ℕ) : Prop where
  k1 : ((K h 1 : ℤ) = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((0 : ℤ) + (h 0 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k2 : ((K h 2 : ℤ) = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k3 : ((K h 3 : ℤ) = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k4 : ((K h 4 : ℤ) = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k5 : ((K h 5 : ℤ) = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k6 : ((K h 6 : ℤ) = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k7 : ((K h 7 : ℤ) = (max (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min ((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k8 : ((K h 8 : ℤ) = (max (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - (((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ))))) (min (((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k9 : ((K h 9 : ℤ) = (max (0 : ℤ) (min ((0 : ℤ) + (h 0 : ℤ)) ((n : ℤ) - ((((((((((0 : ℤ) + (h 0 : ℤ)) + (h 1 : ℤ)) + (h 2 : ℤ)) + (h 3 : ℤ)) + (h 4 : ℤ)) + (h 5 : ℤ)) + (h 6 : ℤ)) + (h 7 : ℤ)) + (h 8 : ℤ))))))
  k10 : ((0 : ℤ) = (K h 10 : ℤ))
  e0 : ((E h 0 : ℤ) = (0 : ℤ))
  e1 : ((E h 1 : ℤ) = (max ((K h 1 : ℤ) - (K h 2 : ℤ)) (0 : ℤ)))
  e2 : ((E h 2 : ℤ) = (max ((K h 2 : ℤ) - (K h 3 : ℤ)) (0 : ℤ)))
  e3 : ((E h 3 : ℤ) = (max ((K h 3 : ℤ) - (K h 4 : ℤ)) (0 : ℤ)))
  e4 : ((E h 4 : ℤ) = (max ((K h 4 : ℤ) - (K h 5 : ℤ)) (0 : ℤ)))
  e5 : ((E h 5 : ℤ) = (max ((K h 5 : ℤ) - (K h 6 : ℤ)) (0 : ℤ)))
  e6 : ((E h 6 : ℤ) = (max ((K h 6 : ℤ) - (K h 7 : ℤ)) (0 : ℤ)))
  e7 : ((E h 7 : ℤ) = (max ((K h 7 : ℤ) - (K h 8 : ℤ)) (0 : ℤ)))
  e8 : ((E h 8 : ℤ) = (max ((K h 8 : ℤ) - (K h 9 : ℤ)) (0 : ℤ)))
  e9 : ((E h 9 : ℤ) = (max ((K h 9 : ℤ) - (K h 10 : ℤ)) (0 : ℤ)))
  center : ((Z n h : ℤ) = (max ((n : ℤ) - ((2 : ℤ) * ((E h 0 : ℤ) + (E h 1 : ℤ) + (E h 2 : ℤ) + (E h 3 : ℤ) + (E h 4 : ℤ) + (E h 5 : ℤ) + (E h 6 : ℤ) + (E h 7 : ℤ) + (E h 8 : ℤ) + (E h 9 : ℤ)))) (0 : ℤ)))
  lpos : ((L : ℤ) ≥ (1 : ℤ))
  l_le_h : ((L : ℤ) ≤ (H : ℤ))
  hbound : ((H : ℤ) ≤ (9 : ℤ))
  l_support : ((((L : ℤ) = (1 : ℤ)) ∧ ((E h 1 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (2 : ℤ)) ∧ ((E h 2 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (3 : ℤ)) ∧ ((E h 3 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (4 : ℤ)) ∧ ((E h 4 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (5 : ℤ)) ∧ ((E h 5 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (6 : ℤ)) ∧ ((E h 6 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (7 : ℤ)) ∧ ((E h 7 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (8 : ℤ)) ∧ ((E h 8 : ℤ) > (0 : ℤ))) ∨ (((L : ℤ) = (9 : ℤ)) ∧ ((E h 9 : ℤ) > (0 : ℤ))))
  h_support : ((((H : ℤ) = (1 : ℤ)) ∧ ((E h 1 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (2 : ℤ)) ∧ ((E h 2 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (3 : ℤ)) ∧ ((E h 3 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (4 : ℤ)) ∧ ((E h 4 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (5 : ℤ)) ∧ ((E h 5 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (6 : ℤ)) ∧ ((E h 6 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (7 : ℤ)) ∧ ((E h 7 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (8 : ℤ)) ∧ ((E h 8 : ℤ) > (0 : ℤ))) ∨ (((H : ℤ) = (9 : ℤ)) ∧ ((E h 9 : ℤ) > (0 : ℤ))))
  supp1 : (((E h 1 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (1 : ℤ)) ∧ ((H : ℤ) ≥ (1 : ℤ))))
  supp2 : (((E h 2 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (2 : ℤ)) ∧ ((H : ℤ) ≥ (2 : ℤ))))
  supp3 : (((E h 3 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (3 : ℤ)) ∧ ((H : ℤ) ≥ (3 : ℤ))))
  supp4 : (((E h 4 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (4 : ℤ)) ∧ ((H : ℤ) ≥ (4 : ℤ))))
  supp5 : (((E h 5 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (5 : ℤ)) ∧ ((H : ℤ) ≥ (5 : ℤ))))
  supp6 : (((E h 6 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (6 : ℤ)) ∧ ((H : ℤ) ≥ (6 : ℤ))))
  supp7 : (((E h 7 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (7 : ℤ)) ∧ ((H : ℤ) ≥ (7 : ℤ))))
  supp8 : (((E h 8 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (8 : ℤ)) ∧ ((H : ℤ) ≥ (8 : ℤ))))
  supp9 : (((E h 9 : ℤ) > (0 : ℤ)) → (((L : ℤ) ≤ (9 : ℤ)) ∧ ((H : ℤ) ≥ (9 : ℤ))))
  out0 : ((k 0 : ℤ) = ((((E h 0 : ℤ) + (E h 9 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out1 : ((k 1 : ℤ) = ((((E h 1 : ℤ) + (E h 8 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out2 : ((k 2 : ℤ) = ((((E h 2 : ℤ) + (E h 7 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out3 : ((k 3 : ℤ) = ((((E h 3 : ℤ) + (E h 6 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out4 : ((k 4 : ℤ) = ((((E h 4 : ℤ) + (E h 5 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out5 : ((k 5 : ℤ) = ((((E h 5 : ℤ) + (E h 4 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out6 : ((k 6 : ℤ) = ((((E h 6 : ℤ) + (E h 3 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out7 : ((k 7 : ℤ) = ((((E h 7 : ℤ) + (E h 2 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out8 : ((k 8 : ℤ) = ((((E h 8 : ℤ) + (E h 1 : ℤ)) + (0 : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))
  out9 : ((k 9 : ℤ) = ((((E h 9 : ℤ) + (E h 0 : ℤ)) + (Z n h : ℤ)) + ((((if (((10 : ℤ) - (H : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - (H : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if (((L : ℤ) - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if ((L : ℤ) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem phase_facts (n : ℕ) (h k : Fin 10 → ℕ) (L H : ℕ)
    (hw : (∑ j, h j)=n) (hL : 0<E h L) (hH : 0<E h H)
    (hs : ∀ d, 0<E h d → L≤d ∧ d≤H) (ho : Output n h k L H) :
    PhaseFacts n h k L H := by
  have hLb := positive_E_bounds h hL
  have hHb := positive_E_bounds h hH
  have hLH := (hs L hL).2
  have hLp := hLb.1
  have hLu := hLb.2
  have hHp := hHb.1
  have hHu := hHb.2
  refine {
    k1 := cast_K1 n h hw
    k2 := cast_K2 n h hw
    k3 := cast_K3 n h hw
    k4 := cast_K4 n h hw
    k5 := cast_K5 n h hw
    k6 := cast_K6 n h hw
    k7 := cast_K7 n h hw
    k8 := cast_K8 n h hw
    k9 := cast_K9 n h hw
    k10 := cast_K10 n h hw
    e0 := by simp [E]
    e1 := by simpa using cast_E h (d:=1) (by decide)
    e2 := by simpa using cast_E h (d:=2) (by decide)
    e3 := by simpa using cast_E h (d:=3) (by decide)
    e4 := by simpa using cast_E h (d:=4) (by decide)
    e5 := by simpa using cast_E h (d:=5) (by decide)
    e6 := by simpa using cast_E h (d:=6) (by decide)
    e7 := by simpa using cast_E h (d:=7) (by decide)
    e8 := by simpa using cast_E h (d:=8) (by decide)
    e9 := by simpa using cast_E h (d:=9) (by decide)
    center := by simp [Z, cast_sub_max, sum_range_succ, Nat.cast_add, Nat.cast_mul]
    lpos := by omega
    l_le_h := by omega
    hbound := by omega
    l_support := by interval_cases L <;> norm_num at * <;> omega
    h_support := by interval_cases H <;> norm_num at * <;> omega
    supp1 := by intro hd; have hb := hs 1 (by omega); constructor <;> omega
    supp2 := by intro hd; have hb := hs 2 (by omega); constructor <;> omega
    supp3 := by intro hd; have hb := hs 3 (by omega); constructor <;> omega
    supp4 := by intro hd; have hb := hs 4 (by omega); constructor <;> omega
    supp5 := by intro hd; have hb := hs 5 (by omega); constructor <;> omega
    supp6 := by intro hd; have hb := hs 6 (by omega); constructor <;> omega
    supp7 := by intro hd; have hb := hs 7 (by omega); constructor <;> omega
    supp8 := by intro hd; have hb := hs 8 (by omega); constructor <;> omega
    supp9 := by intro hd; have hb := hs 9 (by omega); constructor <;> omega
    out0 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 0
    out1 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 1
    out2 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 2
    out3 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 3
    out4 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 4
    out5 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 5
    out6 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 6
    out7 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 7
    out8 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 8
    out9 := by simpa using output_cast n h k L H hLb.1 hHb.2 ho 9
  }

end MathFleetW11.KaprekarThresholdAdapter
/- End component: ThresholdAdapter.lean. -/

/- Begin credited component: KnownFamily.lean. -/

/-!
Parameter reconstruction for the exact exceptional Kaprekar histogram families.
This is a supporting lemma for the existing coverage target, not a new reduction
or a standalone completion claim. Source reviewed; awaiting Lean compilation.
-/

namespace MathFleetW11.KaprekarCoverage

def phaseA (a b c : ℕ) : Fin 10 → ℕ :=
  ![1, a, 0, b+1, c+2, c+1, b+2, 0, a+1, 0]

def phaseB (a b c : ℕ) : Fin 10 → ℕ :=
  ![1, c, a+2, b+1, 0, 0, b+1, a+1, c+2, 0]

def phaseC (a b c : ℕ) : Fin 10 → ℕ :=
  ![0, 0, c+2, b+1, a+1, a+1, b+2, c, 1, 0]

def KnownFamilyNat (h : Fin 10 → ℕ) : Prop :=
  (h 0 = 1 ∧ h 2 = 0 ∧ h 7 = 0 ∧ h 9 = 0 ∧
    1 ≤ h 3 ∧ 2 ≤ h 4 ∧ h 5 + 1 = h 4 ∧
    h 6 = h 3 + 1 ∧ h 8 = h 1 + 1) ∨
  (h 0 = 1 ∧ h 4 = 0 ∧ h 5 = 0 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ h 6 = h 3 ∧
    h 7 + 1 = h 2 ∧ h 8 = h 1 + 2) ∨
  (h 0 = 0 ∧ h 1 = 0 ∧ h 8 = 1 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ 1 ≤ h 4 ∧
    h 5 = h 4 ∧ h 6 = h 3 + 1 ∧ h 7 + 2 = h 2)

/-- The integer predicate is exactly the arithmetic model's predicate. -/
def KnownFamilyInt (h : Fin 10 → ℤ) : Prop :=
  (h 0 = 1 ∧ h 2 = 0 ∧ h 7 = 0 ∧ h 9 = 0 ∧
    1 ≤ h 3 ∧ 2 ≤ h 4 ∧ h 5 = h 4 - 1 ∧
    h 6 = h 3 + 1 ∧ h 8 = h 1 + 1) ∨
  (h 0 = 1 ∧ h 4 = 0 ∧ h 5 = 0 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ h 6 = h 3 ∧
    h 7 = h 2 - 1 ∧ h 8 = h 1 + 2) ∨
  (h 0 = 0 ∧ h 1 = 0 ∧ h 8 = 1 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ 1 ≤ h 4 ∧
    h 5 = h 4 ∧ h 6 = h 3 + 1 ∧ h 7 = h 2 - 2)

theorem knownFamily_nat_of_int (h : Fin 10 → ℕ)
    (hh : KnownFamilyInt (fun i => (h i : ℤ))) : KnownFamilyNat h := by
  dsimp only [KnownFamilyInt] at hh
  dsimp only [KnownFamilyNat]
  rcases hh with hA | hB | hC
  · rcases hA with ⟨h0, h2, h7, h9, h3, h4, h5, h6, h8⟩
    left
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  · rcases hB with ⟨h0, h4, h5, h9, h2, h3, h6, h7, h8⟩
    right; left
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  · rcases hC with ⟨h0, h1, h8, h9, h2, h3, h4, h5, h6, h7⟩
    right; right
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩

theorem sum_phaseA (a b c : ℕ) :
    (∑ i : Fin 10, phaseA a b c i) = 8 + 2*(a+b+c) := by
  simp [phaseA, Fin.sum_univ_succ] <;> omega

theorem sum_phaseB (a b c : ℕ) :
    (∑ i : Fin 10, phaseB a b c i) = 8 + 2*(a+b+c) := by
  simp [phaseB, Fin.sum_univ_succ] <;> omega

theorem sum_phaseC (a b c : ℕ) :
    (∑ i : Fin 10, phaseC a b c i) = 8 + 2*(a+b+c) := by
  simp [phaseC, Fin.sum_univ_succ] <;> omega

theorem knownFamily_witness (h : Fin 10 → ℕ) (hh : KnownFamilyNat h) :
    ∃ a b c : ℕ, h = phaseA a b c ∨ h = phaseB a b c ∨ h = phaseC a b c := by
  rcases hh with hA | hB | hC
  · rcases hA with ⟨h0, h2, h7, h9, h3, h4, h5, h6, h8⟩
    refine ⟨h 1, h 3 - 1, h 4 - 2, Or.inl ?_⟩
    funext i
    fin_cases i <;> simp [phaseA] <;> omega
  · rcases hB with ⟨h0, h4, h5, h9, h2, h3, h6, h7, h8⟩
    refine ⟨h 2 - 2, h 3 - 1, h 1, Or.inr (Or.inl ?_)⟩
    funext i
    fin_cases i <;> simp [phaseB] <;> omega
  · rcases hC with ⟨h0, h1, h8, h9, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h 4 - 1, h 3 - 1, h 2 - 2, Or.inr (Or.inr ?_)⟩
    funext i
    fin_cases i <;> simp [phaseC] <;> omega

theorem knownFamily_with_width (h : Fin 10 → ℕ) (n : ℕ)
    (hw : (∑ i : Fin 10, h i) = n) (hh : KnownFamilyNat h) :
    ∃ a b c : ℕ, 8 + 2*(a+b+c) = n ∧
      (h = phaseA a b c ∨ h = phaseB a b c ∨ h = phaseC a b c) := by
  obtain ⟨a, b, c, hf⟩ := knownFamily_witness h hh
  refine ⟨a, b, c, ?_, hf⟩
  have hs : (∑ i : Fin 10, h i) = 8 + 2*(a+b+c) := by
    rcases hf with rfl | rfl | rfl
    · exact sum_phaseA a b c
    · exact sum_phaseB a b c
    · exact sum_phaseC a b c
  exact hs.symm.trans hw

theorem knownFamily_int_with_width (h : Fin 10 → ℕ) (n : ℕ)
    (hw : (∑ i : Fin 10, h i) = n)
    (hh : KnownFamilyInt (fun i => (h i : ℤ))) :
    ∃ a b c : ℕ, 8 + 2*(a+b+c) = n ∧
      (h = phaseA a b c ∨ h = phaseB a b c ∨ h = phaseC a b c) :=
  knownFamily_with_width h n hw (knownFamily_nat_of_int h hh)

end MathFleetW11.KaprekarCoverage
/- End component: KnownFamily.lean. -/

/- Begin credited component: NoNineArithmetic.lean. -/

/-! Research proof attempt for the exact recovered arithmetic leaf.
No external solver result is assumed. Compilation and a canonical
adapter are still required; this is not an official submission. -/

namespace MathFleetW11.KaprekarCoverageResearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem noNine_arithmetic_exclusion
    (E0_0 E0_1 E0_2 E0_3 E0_4 E0_5 E0_6 E0_7 : ℤ)
    (E0_8 E0_9 E1_0 E1_1 E1_2 E1_3 E1_4 E1_5 : ℤ)
    (E1_6 E1_7 E1_8 E1_9 E2_0 E2_1 E2_2 E2_3 : ℤ)
    (E2_4 E2_5 E2_6 E2_7 E2_8 E2_9 H0 H1 : ℤ)
    (H2 K0_1 K0_10 K0_2 K0_3 K0_4 K0_5 K0_6 : ℤ)
    (K0_7 K0_8 K0_9 K1_1 K1_10 K1_2 K1_3 K1_4 : ℤ)
    (K1_5 K1_6 K1_7 K1_8 K1_9 K2_1 K2_10 K2_2 : ℤ)
    (K2_3 K2_4 K2_5 K2_6 K2_7 K2_8 K2_9 L0 : ℤ)
    (L1 L2 center0 center1 center2 h0_0 h0_1 h0_2 : ℤ)
    (h0_3 h0_4 h0_5 h0_6 h0_7 h0_8 h0_9 h1_0 : ℤ)
    (h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 h1_8 : ℤ)
    (h1_9 h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 : ℤ)
    (h2_7 h2_8 h2_9 n : ℤ)
    (c0000 : (n ≥ (0 : ℤ)))
    (c0001 : (h0_0 ≥ (0 : ℤ)))
    (c0002 : (h0_1 ≥ (0 : ℤ)))
    (c0003 : (h0_2 ≥ (0 : ℤ)))
    (c0004 : (h0_3 ≥ (0 : ℤ)))
    (c0005 : (h0_4 ≥ (0 : ℤ)))
    (c0006 : (h0_5 ≥ (0 : ℤ)))
    (c0007 : (h0_6 ≥ (0 : ℤ)))
    (c0008 : (h0_7 ≥ (0 : ℤ)))
    (c0009 : (h0_8 ≥ (0 : ℤ)))
    (c0010 : (h0_9 ≥ (0 : ℤ)))
    (c0011 : ((h0_0 + h0_1 + h0_2 + h0_3 + h0_4 + h0_5 + h0_6 + h0_7 + h0_8 + h0_9) = n))
    (c0012 : (h0_0 ≤ (1 : ℤ)))
    (c0013 : (h1_0 ≥ (0 : ℤ)))
    (c0014 : (h1_1 ≥ (0 : ℤ)))
    (c0015 : (h1_2 ≥ (0 : ℤ)))
    (c0016 : (h1_3 ≥ (0 : ℤ)))
    (c0017 : (h1_4 ≥ (0 : ℤ)))
    (c0018 : (h1_5 ≥ (0 : ℤ)))
    (c0019 : (h1_6 ≥ (0 : ℤ)))
    (c0020 : (h1_7 ≥ (0 : ℤ)))
    (c0021 : (h1_8 ≥ (0 : ℤ)))
    (c0022 : (h1_9 ≥ (0 : ℤ)))
    (c0023 : ((h1_0 + h1_1 + h1_2 + h1_3 + h1_4 + h1_5 + h1_6 + h1_7 + h1_8 + h1_9) = n))
    (c0024 : (h1_0 ≤ (1 : ℤ)))
    (c0025 : (h2_0 ≥ (0 : ℤ)))
    (c0026 : (h2_1 ≥ (0 : ℤ)))
    (c0027 : (h2_2 ≥ (0 : ℤ)))
    (c0028 : (h2_3 ≥ (0 : ℤ)))
    (c0029 : (h2_4 ≥ (0 : ℤ)))
    (c0030 : (h2_5 ≥ (0 : ℤ)))
    (c0031 : (h2_6 ≥ (0 : ℤ)))
    (c0032 : (h2_7 ≥ (0 : ℤ)))
    (c0033 : (h2_8 ≥ (0 : ℤ)))
    (c0034 : (h2_9 ≥ (0 : ℤ)))
    (c0035 : ((h2_0 + h2_1 + h2_2 + h2_3 + h2_4 + h2_5 + h2_6 + h2_7 + h2_8 + h2_9) = n))
    (c0036 : (h2_0 ≤ (1 : ℤ)))
    (c0037 : (K0_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((0 : ℤ) + h0_0)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((0 : ℤ) + h0_0) + h0_1)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0038 : (K0_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((0 : ℤ) + h0_0) + h0_1)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0039 : (K0_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0040 : (K0_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0041 : (K0_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0042 : (K0_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0043 : (K0_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0044 : (K0_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0045 : (K0_9 = (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0046 : ((0 : ℤ) = K0_10))
    (c0047 : (E0_0 = (0 : ℤ)))
    (c0048 : (E0_1 = (max (K0_1 - K0_2) (0 : ℤ))))
    (c0049 : (E0_2 = (max (K0_2 - K0_3) (0 : ℤ))))
    (c0050 : (E0_3 = (max (K0_3 - K0_4) (0 : ℤ))))
    (c0051 : (E0_4 = (max (K0_4 - K0_5) (0 : ℤ))))
    (c0052 : (E0_5 = (max (K0_5 - K0_6) (0 : ℤ))))
    (c0053 : (E0_6 = (max (K0_6 - K0_7) (0 : ℤ))))
    (c0054 : (E0_7 = (max (K0_7 - K0_8) (0 : ℤ))))
    (c0055 : (E0_8 = (max (K0_8 - K0_9) (0 : ℤ))))
    (c0056 : (E0_9 = (max (K0_9 - K0_10) (0 : ℤ))))
    (c0057 : (center0 = (max (n - ((2 : ℤ) * (E0_0 + E0_1 + E0_2 + E0_3 + E0_4 + E0_5 + E0_6 + E0_7 + E0_8 + E0_9))) (0 : ℤ))))
    (c0058 : (L0 ≥ (1 : ℤ)))
    (c0059 : (L0 ≤ H0))
    (c0060 : (H0 ≤ (9 : ℤ)))
    (c0061 : (((L0 = (1 : ℤ)) ∧ (E0_1 > (0 : ℤ))) ∨ ((L0 = (2 : ℤ)) ∧ (E0_2 > (0 : ℤ))) ∨ ((L0 = (3 : ℤ)) ∧ (E0_3 > (0 : ℤ))) ∨ ((L0 = (4 : ℤ)) ∧ (E0_4 > (0 : ℤ))) ∨ ((L0 = (5 : ℤ)) ∧ (E0_5 > (0 : ℤ))) ∨ ((L0 = (6 : ℤ)) ∧ (E0_6 > (0 : ℤ))) ∨ ((L0 = (7 : ℤ)) ∧ (E0_7 > (0 : ℤ))) ∨ ((L0 = (8 : ℤ)) ∧ (E0_8 > (0 : ℤ))) ∨ ((L0 = (9 : ℤ)) ∧ (E0_9 > (0 : ℤ)))))
    (c0062 : (((H0 = (1 : ℤ)) ∧ (E0_1 > (0 : ℤ))) ∨ ((H0 = (2 : ℤ)) ∧ (E0_2 > (0 : ℤ))) ∨ ((H0 = (3 : ℤ)) ∧ (E0_3 > (0 : ℤ))) ∨ ((H0 = (4 : ℤ)) ∧ (E0_4 > (0 : ℤ))) ∨ ((H0 = (5 : ℤ)) ∧ (E0_5 > (0 : ℤ))) ∨ ((H0 = (6 : ℤ)) ∧ (E0_6 > (0 : ℤ))) ∨ ((H0 = (7 : ℤ)) ∧ (E0_7 > (0 : ℤ))) ∨ ((H0 = (8 : ℤ)) ∧ (E0_8 > (0 : ℤ))) ∨ ((H0 = (9 : ℤ)) ∧ (E0_9 > (0 : ℤ)))))
    (c0063 : ((E0_1 > (0 : ℤ)) → ((L0 ≤ (1 : ℤ)) ∧ (H0 ≥ (1 : ℤ)))))
    (c0064 : ((E0_2 > (0 : ℤ)) → ((L0 ≤ (2 : ℤ)) ∧ (H0 ≥ (2 : ℤ)))))
    (c0065 : ((E0_3 > (0 : ℤ)) → ((L0 ≤ (3 : ℤ)) ∧ (H0 ≥ (3 : ℤ)))))
    (c0066 : ((E0_4 > (0 : ℤ)) → ((L0 ≤ (4 : ℤ)) ∧ (H0 ≥ (4 : ℤ)))))
    (c0067 : ((E0_5 > (0 : ℤ)) → ((L0 ≤ (5 : ℤ)) ∧ (H0 ≥ (5 : ℤ)))))
    (c0068 : ((E0_6 > (0 : ℤ)) → ((L0 ≤ (6 : ℤ)) ∧ (H0 ≥ (6 : ℤ)))))
    (c0069 : ((E0_7 > (0 : ℤ)) → ((L0 ≤ (7 : ℤ)) ∧ (H0 ≥ (7 : ℤ)))))
    (c0070 : ((E0_8 > (0 : ℤ)) → ((L0 ≤ (8 : ℤ)) ∧ (H0 ≥ (8 : ℤ)))))
    (c0071 : ((E0_9 > (0 : ℤ)) → ((L0 ≤ (9 : ℤ)) ∧ (H0 ≥ (9 : ℤ)))))
    (c0072 : (h1_0 = (((E0_0 + E0_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0073 : (h1_1 = (((E0_1 + E0_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0074 : (h1_2 = (((E0_2 + E0_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0075 : (h1_3 = (((E0_3 + E0_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0076 : (h1_4 = (((E0_4 + E0_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0077 : (h1_5 = (((E0_5 + E0_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0078 : (h1_6 = (((E0_6 + E0_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0079 : (h1_7 = (((E0_7 + E0_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0080 : (h1_8 = (((E0_8 + E0_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0081 : (h1_9 = (((E0_9 + E0_0) + center0) + ((((if (((10 : ℤ) - H0) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0082 : (K1_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((0 : ℤ) + h1_0)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((0 : ℤ) + h1_0) + h1_1)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0083 : (K1_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((0 : ℤ) + h1_0) + h1_1)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0084 : (K1_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0085 : (K1_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0086 : (K1_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0087 : (K1_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0088 : (K1_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0089 : (K1_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0090 : (K1_9 = (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0091 : ((0 : ℤ) = K1_10))
    (c0092 : (E1_0 = (0 : ℤ)))
    (c0093 : (E1_1 = (max (K1_1 - K1_2) (0 : ℤ))))
    (c0094 : (E1_2 = (max (K1_2 - K1_3) (0 : ℤ))))
    (c0095 : (E1_3 = (max (K1_3 - K1_4) (0 : ℤ))))
    (c0096 : (E1_4 = (max (K1_4 - K1_5) (0 : ℤ))))
    (c0097 : (E1_5 = (max (K1_5 - K1_6) (0 : ℤ))))
    (c0098 : (E1_6 = (max (K1_6 - K1_7) (0 : ℤ))))
    (c0099 : (E1_7 = (max (K1_7 - K1_8) (0 : ℤ))))
    (c0100 : (E1_8 = (max (K1_8 - K1_9) (0 : ℤ))))
    (c0101 : (E1_9 = (max (K1_9 - K1_10) (0 : ℤ))))
    (c0102 : (center1 = (max (n - ((2 : ℤ) * (E1_0 + E1_1 + E1_2 + E1_3 + E1_4 + E1_5 + E1_6 + E1_7 + E1_8 + E1_9))) (0 : ℤ))))
    (c0103 : (L1 ≥ (1 : ℤ)))
    (c0104 : (L1 ≤ H1))
    (c0105 : (H1 ≤ (9 : ℤ)))
    (c0106 : (((L1 = (1 : ℤ)) ∧ (E1_1 > (0 : ℤ))) ∨ ((L1 = (2 : ℤ)) ∧ (E1_2 > (0 : ℤ))) ∨ ((L1 = (3 : ℤ)) ∧ (E1_3 > (0 : ℤ))) ∨ ((L1 = (4 : ℤ)) ∧ (E1_4 > (0 : ℤ))) ∨ ((L1 = (5 : ℤ)) ∧ (E1_5 > (0 : ℤ))) ∨ ((L1 = (6 : ℤ)) ∧ (E1_6 > (0 : ℤ))) ∨ ((L1 = (7 : ℤ)) ∧ (E1_7 > (0 : ℤ))) ∨ ((L1 = (8 : ℤ)) ∧ (E1_8 > (0 : ℤ))) ∨ ((L1 = (9 : ℤ)) ∧ (E1_9 > (0 : ℤ)))))
    (c0107 : (((H1 = (1 : ℤ)) ∧ (E1_1 > (0 : ℤ))) ∨ ((H1 = (2 : ℤ)) ∧ (E1_2 > (0 : ℤ))) ∨ ((H1 = (3 : ℤ)) ∧ (E1_3 > (0 : ℤ))) ∨ ((H1 = (4 : ℤ)) ∧ (E1_4 > (0 : ℤ))) ∨ ((H1 = (5 : ℤ)) ∧ (E1_5 > (0 : ℤ))) ∨ ((H1 = (6 : ℤ)) ∧ (E1_6 > (0 : ℤ))) ∨ ((H1 = (7 : ℤ)) ∧ (E1_7 > (0 : ℤ))) ∨ ((H1 = (8 : ℤ)) ∧ (E1_8 > (0 : ℤ))) ∨ ((H1 = (9 : ℤ)) ∧ (E1_9 > (0 : ℤ)))))
    (c0108 : ((E1_1 > (0 : ℤ)) → ((L1 ≤ (1 : ℤ)) ∧ (H1 ≥ (1 : ℤ)))))
    (c0109 : ((E1_2 > (0 : ℤ)) → ((L1 ≤ (2 : ℤ)) ∧ (H1 ≥ (2 : ℤ)))))
    (c0110 : ((E1_3 > (0 : ℤ)) → ((L1 ≤ (3 : ℤ)) ∧ (H1 ≥ (3 : ℤ)))))
    (c0111 : ((E1_4 > (0 : ℤ)) → ((L1 ≤ (4 : ℤ)) ∧ (H1 ≥ (4 : ℤ)))))
    (c0112 : ((E1_5 > (0 : ℤ)) → ((L1 ≤ (5 : ℤ)) ∧ (H1 ≥ (5 : ℤ)))))
    (c0113 : ((E1_6 > (0 : ℤ)) → ((L1 ≤ (6 : ℤ)) ∧ (H1 ≥ (6 : ℤ)))))
    (c0114 : ((E1_7 > (0 : ℤ)) → ((L1 ≤ (7 : ℤ)) ∧ (H1 ≥ (7 : ℤ)))))
    (c0115 : ((E1_8 > (0 : ℤ)) → ((L1 ≤ (8 : ℤ)) ∧ (H1 ≥ (8 : ℤ)))))
    (c0116 : ((E1_9 > (0 : ℤ)) → ((L1 ≤ (9 : ℤ)) ∧ (H1 ≥ (9 : ℤ)))))
    (c0117 : (h2_0 = (((E1_0 + E1_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0118 : (h2_1 = (((E1_1 + E1_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0119 : (h2_2 = (((E1_2 + E1_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0120 : (h2_3 = (((E1_3 + E1_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0121 : (h2_4 = (((E1_4 + E1_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0122 : (h2_5 = (((E1_5 + E1_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0123 : (h2_6 = (((E1_6 + E1_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0124 : (h2_7 = (((E1_7 + E1_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0125 : (h2_8 = (((E1_8 + E1_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0126 : (h2_9 = (((E1_9 + E1_0) + center1) + ((((if (((10 : ℤ) - H1) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0127 : (K2_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((0 : ℤ) + h2_0)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((0 : ℤ) + h2_0) + h2_1)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0128 : (K2_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((0 : ℤ) + h2_0) + h2_1)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0129 : (K2_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0130 : (K2_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0131 : (K2_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0132 : (K2_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0133 : (K2_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0134 : (K2_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0135 : (K2_9 = (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0136 : ((0 : ℤ) = K2_10))
    (c0137 : (E2_0 = (0 : ℤ)))
    (c0138 : (E2_1 = (max (K2_1 - K2_2) (0 : ℤ))))
    (c0139 : (E2_2 = (max (K2_2 - K2_3) (0 : ℤ))))
    (c0140 : (E2_3 = (max (K2_3 - K2_4) (0 : ℤ))))
    (c0141 : (E2_4 = (max (K2_4 - K2_5) (0 : ℤ))))
    (c0142 : (E2_5 = (max (K2_5 - K2_6) (0 : ℤ))))
    (c0143 : (E2_6 = (max (K2_6 - K2_7) (0 : ℤ))))
    (c0144 : (E2_7 = (max (K2_7 - K2_8) (0 : ℤ))))
    (c0145 : (E2_8 = (max (K2_8 - K2_9) (0 : ℤ))))
    (c0146 : (E2_9 = (max (K2_9 - K2_10) (0 : ℤ))))
    (c0147 : (center2 = (max (n - ((2 : ℤ) * (E2_0 + E2_1 + E2_2 + E2_3 + E2_4 + E2_5 + E2_6 + E2_7 + E2_8 + E2_9))) (0 : ℤ))))
    (c0148 : (L2 ≥ (1 : ℤ)))
    (c0149 : (L2 ≤ H2))
    (c0150 : (H2 ≤ (9 : ℤ)))
    (c0151 : (((L2 = (1 : ℤ)) ∧ (E2_1 > (0 : ℤ))) ∨ ((L2 = (2 : ℤ)) ∧ (E2_2 > (0 : ℤ))) ∨ ((L2 = (3 : ℤ)) ∧ (E2_3 > (0 : ℤ))) ∨ ((L2 = (4 : ℤ)) ∧ (E2_4 > (0 : ℤ))) ∨ ((L2 = (5 : ℤ)) ∧ (E2_5 > (0 : ℤ))) ∨ ((L2 = (6 : ℤ)) ∧ (E2_6 > (0 : ℤ))) ∨ ((L2 = (7 : ℤ)) ∧ (E2_7 > (0 : ℤ))) ∨ ((L2 = (8 : ℤ)) ∧ (E2_8 > (0 : ℤ))) ∨ ((L2 = (9 : ℤ)) ∧ (E2_9 > (0 : ℤ)))))
    (c0152 : (((H2 = (1 : ℤ)) ∧ (E2_1 > (0 : ℤ))) ∨ ((H2 = (2 : ℤ)) ∧ (E2_2 > (0 : ℤ))) ∨ ((H2 = (3 : ℤ)) ∧ (E2_3 > (0 : ℤ))) ∨ ((H2 = (4 : ℤ)) ∧ (E2_4 > (0 : ℤ))) ∨ ((H2 = (5 : ℤ)) ∧ (E2_5 > (0 : ℤ))) ∨ ((H2 = (6 : ℤ)) ∧ (E2_6 > (0 : ℤ))) ∨ ((H2 = (7 : ℤ)) ∧ (E2_7 > (0 : ℤ))) ∨ ((H2 = (8 : ℤ)) ∧ (E2_8 > (0 : ℤ))) ∨ ((H2 = (9 : ℤ)) ∧ (E2_9 > (0 : ℤ)))))
    (c0153 : ((E2_1 > (0 : ℤ)) → ((L2 ≤ (1 : ℤ)) ∧ (H2 ≥ (1 : ℤ)))))
    (c0154 : ((E2_2 > (0 : ℤ)) → ((L2 ≤ (2 : ℤ)) ∧ (H2 ≥ (2 : ℤ)))))
    (c0155 : ((E2_3 > (0 : ℤ)) → ((L2 ≤ (3 : ℤ)) ∧ (H2 ≥ (3 : ℤ)))))
    (c0156 : ((E2_4 > (0 : ℤ)) → ((L2 ≤ (4 : ℤ)) ∧ (H2 ≥ (4 : ℤ)))))
    (c0157 : ((E2_5 > (0 : ℤ)) → ((L2 ≤ (5 : ℤ)) ∧ (H2 ≥ (5 : ℤ)))))
    (c0158 : ((E2_6 > (0 : ℤ)) → ((L2 ≤ (6 : ℤ)) ∧ (H2 ≥ (6 : ℤ)))))
    (c0159 : ((E2_7 > (0 : ℤ)) → ((L2 ≤ (7 : ℤ)) ∧ (H2 ≥ (7 : ℤ)))))
    (c0160 : ((E2_8 > (0 : ℤ)) → ((L2 ≤ (8 : ℤ)) ∧ (H2 ≥ (8 : ℤ)))))
    (c0161 : ((E2_9 > (0 : ℤ)) → ((L2 ≤ (9 : ℤ)) ∧ (H2 ≥ (9 : ℤ)))))
    (c0162 : (h0_0 = (((E2_0 + E2_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0163 : (h0_1 = (((E2_1 + E2_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0164 : (h0_2 = (((E2_2 + E2_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0165 : (h0_3 = (((E2_3 + E2_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0166 : (h0_4 = (((E2_4 + E2_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0167 : (h0_5 = (((E2_5 + E2_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0168 : (h0_6 = (((E2_6 + E2_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0169 : (h0_7 = (((E2_7 + E2_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0170 : (h0_8 = (((E2_8 + E2_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0171 : (h0_9 = (((E2_9 + E2_0) + center2) + ((((if (((10 : ℤ) - H2) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0172 : ((((h1_0 ≠ h0_0)) ∧ True) ∨ (((h1_1 ≠ h0_1)) ∧ True) ∨ (((h1_2 ≠ h0_2)) ∧ True) ∨ (((h1_3 ≠ h0_3)) ∧ True) ∨ (((h1_4 ≠ h0_4)) ∧ True) ∨ (((h1_5 ≠ h0_5)) ∧ True) ∨ (((h1_6 ≠ h0_6)) ∧ True) ∨ (((h1_7 ≠ h0_7)) ∧ True) ∨ (((h1_8 ≠ h0_8)) ∧ True) ∨ (((h1_9 ≠ h0_9)) ∧ True)))
    (c0173 : ((((h0_1 ≠ h0_8)) ∧ True) ∨ (((h0_2 ≠ h0_7)) ∧ True) ∨ (((h0_3 ≠ h0_6)) ∧ True) ∨ (((h0_4 ≠ h0_5)) ∧ True)))
    (c0174 : ((h0_9 > (0 : ℤ)) ∨ (h1_9 > (0 : ℤ)) ∨ (h2_9 > (0 : ℤ))))
    : False := by
  grind (splits := 1000) (liaSteps := 2000000) only [max_def, min_def]

end MathFleetW11.KaprekarCoverageResearch
/- End component: NoNineArithmetic.lean. -/

/- Begin credited component: NoNineApplication.lean. -/

/-! Exact no-nine adapter under development. The imported scalar theorem
and threshold lemmas still require ordinary Lean compilation. This file
does not assert official checker acceptance. -/

namespace MathFleetW11.KaprekarNoNineApplication
open MathFleetW11.KaprekarThresholdAdapter
open MathFleetW11.KaprekarCoverageResearch

theorem noNine_natural (n : ℕ) (h k l : Fin 10 → ℕ)
    (hw0 : (∑ i, h i) = n) (hw1 : (∑ i, k i) = n) (hw2 : (∑ i, l i) = n)
    (hz0 : h 0 ≤ 1) (hz1 : k 0 ≤ 1) (hz2 : l 0 ≤ 1)
    (he0 : Edge n h k) (he1 : Edge n k l) (he2 : Edge n l h)
    (hne : k ≠ h) (hub : ¬ (h 1 = h 8 ∧ h 2 = h 7 ∧ h 3 = h 6 ∧ h 4 = h 5)) :
    h 9 = 0 ∧ k 9 = 0 ∧ l 9 = 0 := by
  classical
  rcases he0 with ⟨L0, H0, hL0, hH0, hs0, ho0⟩
  have f0 := phase_facts n h k L0 H0 hw0 hL0 hH0 hs0 ho0
  have sum0 := hw0
  simp [Fin.sum_univ_succ] at sum0
  rcases he1 with ⟨L1, H1, hL1, hH1, hs1, ho1⟩
  have f1 := phase_facts n k l L1 H1 hw1 hL1 hH1 hs1 ho1
  have sum1 := hw1
  simp [Fin.sum_univ_succ] at sum1
  rcases he2 with ⟨L2, H2, hL2, hH2, hs2, ho2⟩
  have f2 := phase_facts n l h L2 H2 hw2 hL2 hH2 hs2 ho2
  have sum2 := hw2
  simp [Fin.sum_univ_succ] at sum2
  have hne' : (k 0 : ℤ) ≠ (h 0 : ℤ) ∨ (k 1 : ℤ) ≠ (h 1 : ℤ) ∨ (k 2 : ℤ) ≠ (h 2 : ℤ) ∨ (k 3 : ℤ) ≠ (h 3 : ℤ) ∨ (k 4 : ℤ) ≠ (h 4 : ℤ) ∨ (k 5 : ℤ) ≠ (h 5 : ℤ) ∨ (k 6 : ℤ) ≠ (h 6 : ℤ) ∨ (k 7 : ℤ) ≠ (h 7 : ℤ) ∨ (k 8 : ℤ) ≠ (h 8 : ℤ) ∨ (k 9 : ℤ) ≠ (h 9 : ℤ) := by
    by_contra hn
    simp only [not_or, not_not] at hn
    rcases hn with ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8, he9⟩
    apply hne
    funext i
    fin_cases i
    · exact_mod_cast he0
    · exact_mod_cast he1
    · exact_mod_cast he2
    · exact_mod_cast he3
    · exact_mod_cast he4
    · exact_mod_cast he5
    · exact_mod_cast he6
    · exact_mod_cast he7
    · exact_mod_cast he8
    · exact_mod_cast he9
  have hub' : (h 1 : ℤ) ≠ (h 8 : ℤ) ∨ (h 2 : ℤ) ≠ (h 7 : ℤ) ∨ (h 3 : ℤ) ≠ (h 6 : ℤ) ∨ (h 4 : ℤ) ≠ (h 5 : ℤ) := by
    by_contra hn
    simp only [not_or, not_not] at hn
    apply hub
    exact ⟨by omega, by omega, by omega, by omega⟩
  by_contra hnine
  have hnine' : (h 9 : ℤ) > 0 ∨ (k 9 : ℤ) > 0 ∨ (l 9 : ℤ) > 0 := by omega
  apply noNine_arithmetic_exclusion
    (E0_0 := (E h 0 : ℤ))
    (E0_1 := (E h 1 : ℤ))
    (E0_2 := (E h 2 : ℤ))
    (E0_3 := (E h 3 : ℤ))
    (E0_4 := (E h 4 : ℤ))
    (E0_5 := (E h 5 : ℤ))
    (E0_6 := (E h 6 : ℤ))
    (E0_7 := (E h 7 : ℤ))
    (E0_8 := (E h 8 : ℤ))
    (E0_9 := (E h 9 : ℤ))
    (E1_0 := (E k 0 : ℤ))
    (E1_1 := (E k 1 : ℤ))
    (E1_2 := (E k 2 : ℤ))
    (E1_3 := (E k 3 : ℤ))
    (E1_4 := (E k 4 : ℤ))
    (E1_5 := (E k 5 : ℤ))
    (E1_6 := (E k 6 : ℤ))
    (E1_7 := (E k 7 : ℤ))
    (E1_8 := (E k 8 : ℤ))
    (E1_9 := (E k 9 : ℤ))
    (E2_0 := (E l 0 : ℤ))
    (E2_1 := (E l 1 : ℤ))
    (E2_2 := (E l 2 : ℤ))
    (E2_3 := (E l 3 : ℤ))
    (E2_4 := (E l 4 : ℤ))
    (E2_5 := (E l 5 : ℤ))
    (E2_6 := (E l 6 : ℤ))
    (E2_7 := (E l 7 : ℤ))
    (E2_8 := (E l 8 : ℤ))
    (E2_9 := (E l 9 : ℤ))
    (H0 := (H0 : ℤ))
    (H1 := (H1 : ℤ))
    (H2 := (H2 : ℤ))
    (K0_1 := (K h 1 : ℤ))
    (K0_10 := (K h 10 : ℤ))
    (K0_2 := (K h 2 : ℤ))
    (K0_3 := (K h 3 : ℤ))
    (K0_4 := (K h 4 : ℤ))
    (K0_5 := (K h 5 : ℤ))
    (K0_6 := (K h 6 : ℤ))
    (K0_7 := (K h 7 : ℤ))
    (K0_8 := (K h 8 : ℤ))
    (K0_9 := (K h 9 : ℤ))
    (K1_1 := (K k 1 : ℤ))
    (K1_10 := (K k 10 : ℤ))
    (K1_2 := (K k 2 : ℤ))
    (K1_3 := (K k 3 : ℤ))
    (K1_4 := (K k 4 : ℤ))
    (K1_5 := (K k 5 : ℤ))
    (K1_6 := (K k 6 : ℤ))
    (K1_7 := (K k 7 : ℤ))
    (K1_8 := (K k 8 : ℤ))
    (K1_9 := (K k 9 : ℤ))
    (K2_1 := (K l 1 : ℤ))
    (K2_10 := (K l 10 : ℤ))
    (K2_2 := (K l 2 : ℤ))
    (K2_3 := (K l 3 : ℤ))
    (K2_4 := (K l 4 : ℤ))
    (K2_5 := (K l 5 : ℤ))
    (K2_6 := (K l 6 : ℤ))
    (K2_7 := (K l 7 : ℤ))
    (K2_8 := (K l 8 : ℤ))
    (K2_9 := (K l 9 : ℤ))
    (L0 := (L0 : ℤ))
    (L1 := (L1 : ℤ))
    (L2 := (L2 : ℤ))
    (center0 := (Z n h : ℤ))
    (center1 := (Z n k : ℤ))
    (center2 := (Z n l : ℤ))
    (h0_0 := (h 0 : ℤ))
    (h0_1 := (h 1 : ℤ))
    (h0_2 := (h 2 : ℤ))
    (h0_3 := (h 3 : ℤ))
    (h0_4 := (h 4 : ℤ))
    (h0_5 := (h 5 : ℤ))
    (h0_6 := (h 6 : ℤ))
    (h0_7 := (h 7 : ℤ))
    (h0_8 := (h 8 : ℤ))
    (h0_9 := (h 9 : ℤ))
    (h1_0 := (k 0 : ℤ))
    (h1_1 := (k 1 : ℤ))
    (h1_2 := (k 2 : ℤ))
    (h1_3 := (k 3 : ℤ))
    (h1_4 := (k 4 : ℤ))
    (h1_5 := (k 5 : ℤ))
    (h1_6 := (k 6 : ℤ))
    (h1_7 := (k 7 : ℤ))
    (h1_8 := (k 8 : ℤ))
    (h1_9 := (k 9 : ℤ))
    (h2_0 := (l 0 : ℤ))
    (h2_1 := (l 1 : ℤ))
    (h2_2 := (l 2 : ℤ))
    (h2_3 := (l 3 : ℤ))
    (h2_4 := (l 4 : ℤ))
    (h2_5 := (l 5 : ℤ))
    (h2_6 := (l 6 : ℤ))
    (h2_7 := (l 7 : ℤ))
    (h2_8 := (l 8 : ℤ))
    (h2_9 := (l 9 : ℤ))
    (n := (n : ℤ))
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · omega
  · exact_mod_cast hz0
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · omega
  · exact_mod_cast hz1
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · omega
  · exact_mod_cast hz2
  · exact f0.k1
  · exact f0.k2
  · exact f0.k3
  · exact f0.k4
  · exact f0.k5
  · exact f0.k6
  · exact f0.k7
  · exact f0.k8
  · exact f0.k9
  · exact f0.k10
  · exact f0.e0
  · exact f0.e1
  · exact f0.e2
  · exact f0.e3
  · exact f0.e4
  · exact f0.e5
  · exact f0.e6
  · exact f0.e7
  · exact f0.e8
  · exact f0.e9
  · exact f0.center
  · exact f0.lpos
  · exact f0.l_le_h
  · exact f0.hbound
  · exact f0.l_support
  · exact f0.h_support
  · exact f0.supp1
  · exact f0.supp2
  · exact f0.supp3
  · exact f0.supp4
  · exact f0.supp5
  · exact f0.supp6
  · exact f0.supp7
  · exact f0.supp8
  · exact f0.supp9
  · exact f0.out0
  · exact f0.out1
  · exact f0.out2
  · exact f0.out3
  · exact f0.out4
  · exact f0.out5
  · exact f0.out6
  · exact f0.out7
  · exact f0.out8
  · exact f0.out9
  · exact f1.k1
  · exact f1.k2
  · exact f1.k3
  · exact f1.k4
  · exact f1.k5
  · exact f1.k6
  · exact f1.k7
  · exact f1.k8
  · exact f1.k9
  · exact f1.k10
  · exact f1.e0
  · exact f1.e1
  · exact f1.e2
  · exact f1.e3
  · exact f1.e4
  · exact f1.e5
  · exact f1.e6
  · exact f1.e7
  · exact f1.e8
  · exact f1.e9
  · exact f1.center
  · exact f1.lpos
  · exact f1.l_le_h
  · exact f1.hbound
  · exact f1.l_support
  · exact f1.h_support
  · exact f1.supp1
  · exact f1.supp2
  · exact f1.supp3
  · exact f1.supp4
  · exact f1.supp5
  · exact f1.supp6
  · exact f1.supp7
  · exact f1.supp8
  · exact f1.supp9
  · exact f1.out0
  · exact f1.out1
  · exact f1.out2
  · exact f1.out3
  · exact f1.out4
  · exact f1.out5
  · exact f1.out6
  · exact f1.out7
  · exact f1.out8
  · exact f1.out9
  · exact f2.k1
  · exact f2.k2
  · exact f2.k3
  · exact f2.k4
  · exact f2.k5
  · exact f2.k6
  · exact f2.k7
  · exact f2.k8
  · exact f2.k9
  · exact f2.k10
  · exact f2.e0
  · exact f2.e1
  · exact f2.e2
  · exact f2.e3
  · exact f2.e4
  · exact f2.e5
  · exact f2.e6
  · exact f2.e7
  · exact f2.e8
  · exact f2.e9
  · exact f2.center
  · exact f2.lpos
  · exact f2.l_le_h
  · exact f2.hbound
  · exact f2.l_support
  · exact f2.h_support
  · exact f2.supp1
  · exact f2.supp2
  · exact f2.supp3
  · exact f2.supp4
  · exact f2.supp5
  · exact f2.supp6
  · exact f2.supp7
  · exact f2.supp8
  · exact f2.supp9
  · exact f2.out0
  · exact f2.out1
  · exact f2.out2
  · exact f2.out3
  · exact f2.out4
  · exact f2.out5
  · exact f2.out6
  · exact f2.out7
  · exact f2.out8
  · exact f2.out9
  · simpa only [and_true] using hne'
  · simpa only [and_true] using hub'
  · exact hnine'

end MathFleetW11.KaprekarNoNineApplication
/- End component: NoNineApplication.lean. -/

/- Begin credited component: ClassifyEightArithmetic.lean. -/

/-! Research proof attempt for the exact recovered arithmetic leaf.
No external solver result is assumed. Compilation and a canonical
adapter are still required; this is not an official submission. -/

namespace MathFleetW11.KaprekarCoverageResearch

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem classifyEight_arithmetic_exclusion
    (E0_0 E0_1 E0_2 E0_3 E0_4 E0_5 E0_6 E0_7 : ℤ)
    (E0_8 E0_9 E1_0 E1_1 E1_2 E1_3 E1_4 E1_5 : ℤ)
    (E1_6 E1_7 E1_8 E1_9 E2_0 E2_1 E2_2 E2_3 : ℤ)
    (E2_4 E2_5 E2_6 E2_7 E2_8 E2_9 H0 H1 : ℤ)
    (H2 K0_1 K0_10 K0_2 K0_3 K0_4 K0_5 K0_6 : ℤ)
    (K0_7 K0_8 K0_9 K1_1 K1_10 K1_2 K1_3 K1_4 : ℤ)
    (K1_5 K1_6 K1_7 K1_8 K1_9 K2_1 K2_10 K2_2 : ℤ)
    (K2_3 K2_4 K2_5 K2_6 K2_7 K2_8 K2_9 L0 : ℤ)
    (L1 L2 center0 center1 center2 h0_0 h0_1 h0_2 : ℤ)
    (h0_3 h0_4 h0_5 h0_6 h0_7 h0_8 h0_9 h1_0 : ℤ)
    (h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 h1_8 : ℤ)
    (h1_9 h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 : ℤ)
    (h2_7 h2_8 h2_9 n : ℤ)
    (c0000 : (n ≥ (0 : ℤ)))
    (c0001 : (h0_0 ≥ (0 : ℤ)))
    (c0002 : (h0_1 ≥ (0 : ℤ)))
    (c0003 : (h0_2 ≥ (0 : ℤ)))
    (c0004 : (h0_3 ≥ (0 : ℤ)))
    (c0005 : (h0_4 ≥ (0 : ℤ)))
    (c0006 : (h0_5 ≥ (0 : ℤ)))
    (c0007 : (h0_6 ≥ (0 : ℤ)))
    (c0008 : (h0_7 ≥ (0 : ℤ)))
    (c0009 : (h0_8 ≥ (0 : ℤ)))
    (c0010 : (h0_9 ≥ (0 : ℤ)))
    (c0011 : ((h0_0 + h0_1 + h0_2 + h0_3 + h0_4 + h0_5 + h0_6 + h0_7 + h0_8 + h0_9) = n))
    (c0012 : (h0_0 ≤ (1 : ℤ)))
    (c0013 : (h1_0 ≥ (0 : ℤ)))
    (c0014 : (h1_1 ≥ (0 : ℤ)))
    (c0015 : (h1_2 ≥ (0 : ℤ)))
    (c0016 : (h1_3 ≥ (0 : ℤ)))
    (c0017 : (h1_4 ≥ (0 : ℤ)))
    (c0018 : (h1_5 ≥ (0 : ℤ)))
    (c0019 : (h1_6 ≥ (0 : ℤ)))
    (c0020 : (h1_7 ≥ (0 : ℤ)))
    (c0021 : (h1_8 ≥ (0 : ℤ)))
    (c0022 : (h1_9 ≥ (0 : ℤ)))
    (c0023 : ((h1_0 + h1_1 + h1_2 + h1_3 + h1_4 + h1_5 + h1_6 + h1_7 + h1_8 + h1_9) = n))
    (c0024 : (h1_0 ≤ (1 : ℤ)))
    (c0025 : (h2_0 ≥ (0 : ℤ)))
    (c0026 : (h2_1 ≥ (0 : ℤ)))
    (c0027 : (h2_2 ≥ (0 : ℤ)))
    (c0028 : (h2_3 ≥ (0 : ℤ)))
    (c0029 : (h2_4 ≥ (0 : ℤ)))
    (c0030 : (h2_5 ≥ (0 : ℤ)))
    (c0031 : (h2_6 ≥ (0 : ℤ)))
    (c0032 : (h2_7 ≥ (0 : ℤ)))
    (c0033 : (h2_8 ≥ (0 : ℤ)))
    (c0034 : (h2_9 ≥ (0 : ℤ)))
    (c0035 : ((h2_0 + h2_1 + h2_2 + h2_3 + h2_4 + h2_5 + h2_6 + h2_7 + h2_8 + h2_9) = n))
    (c0036 : (h2_0 ≤ (1 : ℤ)))
    (c0037 : (K0_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((0 : ℤ) + h0_0)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((0 : ℤ) + h0_0) + h0_1)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0038 : (K0_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((0 : ℤ) + h0_0) + h0_1)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0039 : (K0_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0040 : (K0_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0041 : (K0_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0042 : (K0_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0043 : (K0_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0044 : (K0_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0045 : (K0_9 = (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0046 : ((0 : ℤ) = K0_10))
    (c0047 : (E0_0 = (0 : ℤ)))
    (c0048 : (E0_1 = (max (K0_1 - K0_2) (0 : ℤ))))
    (c0049 : (E0_2 = (max (K0_2 - K0_3) (0 : ℤ))))
    (c0050 : (E0_3 = (max (K0_3 - K0_4) (0 : ℤ))))
    (c0051 : (E0_4 = (max (K0_4 - K0_5) (0 : ℤ))))
    (c0052 : (E0_5 = (max (K0_5 - K0_6) (0 : ℤ))))
    (c0053 : (E0_6 = (max (K0_6 - K0_7) (0 : ℤ))))
    (c0054 : (E0_7 = (max (K0_7 - K0_8) (0 : ℤ))))
    (c0055 : (E0_8 = (max (K0_8 - K0_9) (0 : ℤ))))
    (c0056 : (E0_9 = (max (K0_9 - K0_10) (0 : ℤ))))
    (c0057 : (center0 = (max (n - ((2 : ℤ) * (E0_0 + E0_1 + E0_2 + E0_3 + E0_4 + E0_5 + E0_6 + E0_7 + E0_8 + E0_9))) (0 : ℤ))))
    (c0058 : (L0 ≥ (1 : ℤ)))
    (c0059 : (L0 ≤ H0))
    (c0060 : (H0 ≤ (9 : ℤ)))
    (c0061 : (((L0 = (1 : ℤ)) ∧ (E0_1 > (0 : ℤ))) ∨ ((L0 = (2 : ℤ)) ∧ (E0_2 > (0 : ℤ))) ∨ ((L0 = (3 : ℤ)) ∧ (E0_3 > (0 : ℤ))) ∨ ((L0 = (4 : ℤ)) ∧ (E0_4 > (0 : ℤ))) ∨ ((L0 = (5 : ℤ)) ∧ (E0_5 > (0 : ℤ))) ∨ ((L0 = (6 : ℤ)) ∧ (E0_6 > (0 : ℤ))) ∨ ((L0 = (7 : ℤ)) ∧ (E0_7 > (0 : ℤ))) ∨ ((L0 = (8 : ℤ)) ∧ (E0_8 > (0 : ℤ))) ∨ ((L0 = (9 : ℤ)) ∧ (E0_9 > (0 : ℤ)))))
    (c0062 : (((H0 = (1 : ℤ)) ∧ (E0_1 > (0 : ℤ))) ∨ ((H0 = (2 : ℤ)) ∧ (E0_2 > (0 : ℤ))) ∨ ((H0 = (3 : ℤ)) ∧ (E0_3 > (0 : ℤ))) ∨ ((H0 = (4 : ℤ)) ∧ (E0_4 > (0 : ℤ))) ∨ ((H0 = (5 : ℤ)) ∧ (E0_5 > (0 : ℤ))) ∨ ((H0 = (6 : ℤ)) ∧ (E0_6 > (0 : ℤ))) ∨ ((H0 = (7 : ℤ)) ∧ (E0_7 > (0 : ℤ))) ∨ ((H0 = (8 : ℤ)) ∧ (E0_8 > (0 : ℤ))) ∨ ((H0 = (9 : ℤ)) ∧ (E0_9 > (0 : ℤ)))))
    (c0063 : ((E0_1 > (0 : ℤ)) → ((L0 ≤ (1 : ℤ)) ∧ (H0 ≥ (1 : ℤ)))))
    (c0064 : ((E0_2 > (0 : ℤ)) → ((L0 ≤ (2 : ℤ)) ∧ (H0 ≥ (2 : ℤ)))))
    (c0065 : ((E0_3 > (0 : ℤ)) → ((L0 ≤ (3 : ℤ)) ∧ (H0 ≥ (3 : ℤ)))))
    (c0066 : ((E0_4 > (0 : ℤ)) → ((L0 ≤ (4 : ℤ)) ∧ (H0 ≥ (4 : ℤ)))))
    (c0067 : ((E0_5 > (0 : ℤ)) → ((L0 ≤ (5 : ℤ)) ∧ (H0 ≥ (5 : ℤ)))))
    (c0068 : ((E0_6 > (0 : ℤ)) → ((L0 ≤ (6 : ℤ)) ∧ (H0 ≥ (6 : ℤ)))))
    (c0069 : ((E0_7 > (0 : ℤ)) → ((L0 ≤ (7 : ℤ)) ∧ (H0 ≥ (7 : ℤ)))))
    (c0070 : ((E0_8 > (0 : ℤ)) → ((L0 ≤ (8 : ℤ)) ∧ (H0 ≥ (8 : ℤ)))))
    (c0071 : ((E0_9 > (0 : ℤ)) → ((L0 ≤ (9 : ℤ)) ∧ (H0 ≥ (9 : ℤ)))))
    (c0072 : (h1_0 = (((E0_0 + E0_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0073 : (h1_1 = (((E0_1 + E0_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0074 : (h1_2 = (((E0_2 + E0_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0075 : (h1_3 = (((E0_3 + E0_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0076 : (h1_4 = (((E0_4 + E0_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0077 : (h1_5 = (((E0_5 + E0_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0078 : (h1_6 = (((E0_6 + E0_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0079 : (h1_7 = (((E0_7 + E0_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0080 : (h1_8 = (((E0_8 + E0_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0081 : (h1_9 = (((E0_9 + E0_0) + center0) + ((((if (((10 : ℤ) - H0) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0082 : (K1_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((0 : ℤ) + h1_0)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((0 : ℤ) + h1_0) + h1_1)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0083 : (K1_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((0 : ℤ) + h1_0) + h1_1)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0084 : (K1_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0085 : (K1_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0086 : (K1_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0087 : (K1_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0088 : (K1_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0089 : (K1_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0090 : (K1_9 = (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0091 : ((0 : ℤ) = K1_10))
    (c0092 : (E1_0 = (0 : ℤ)))
    (c0093 : (E1_1 = (max (K1_1 - K1_2) (0 : ℤ))))
    (c0094 : (E1_2 = (max (K1_2 - K1_3) (0 : ℤ))))
    (c0095 : (E1_3 = (max (K1_3 - K1_4) (0 : ℤ))))
    (c0096 : (E1_4 = (max (K1_4 - K1_5) (0 : ℤ))))
    (c0097 : (E1_5 = (max (K1_5 - K1_6) (0 : ℤ))))
    (c0098 : (E1_6 = (max (K1_6 - K1_7) (0 : ℤ))))
    (c0099 : (E1_7 = (max (K1_7 - K1_8) (0 : ℤ))))
    (c0100 : (E1_8 = (max (K1_8 - K1_9) (0 : ℤ))))
    (c0101 : (E1_9 = (max (K1_9 - K1_10) (0 : ℤ))))
    (c0102 : (center1 = (max (n - ((2 : ℤ) * (E1_0 + E1_1 + E1_2 + E1_3 + E1_4 + E1_5 + E1_6 + E1_7 + E1_8 + E1_9))) (0 : ℤ))))
    (c0103 : (L1 ≥ (1 : ℤ)))
    (c0104 : (L1 ≤ H1))
    (c0105 : (H1 ≤ (9 : ℤ)))
    (c0106 : (((L1 = (1 : ℤ)) ∧ (E1_1 > (0 : ℤ))) ∨ ((L1 = (2 : ℤ)) ∧ (E1_2 > (0 : ℤ))) ∨ ((L1 = (3 : ℤ)) ∧ (E1_3 > (0 : ℤ))) ∨ ((L1 = (4 : ℤ)) ∧ (E1_4 > (0 : ℤ))) ∨ ((L1 = (5 : ℤ)) ∧ (E1_5 > (0 : ℤ))) ∨ ((L1 = (6 : ℤ)) ∧ (E1_6 > (0 : ℤ))) ∨ ((L1 = (7 : ℤ)) ∧ (E1_7 > (0 : ℤ))) ∨ ((L1 = (8 : ℤ)) ∧ (E1_8 > (0 : ℤ))) ∨ ((L1 = (9 : ℤ)) ∧ (E1_9 > (0 : ℤ)))))
    (c0107 : (((H1 = (1 : ℤ)) ∧ (E1_1 > (0 : ℤ))) ∨ ((H1 = (2 : ℤ)) ∧ (E1_2 > (0 : ℤ))) ∨ ((H1 = (3 : ℤ)) ∧ (E1_3 > (0 : ℤ))) ∨ ((H1 = (4 : ℤ)) ∧ (E1_4 > (0 : ℤ))) ∨ ((H1 = (5 : ℤ)) ∧ (E1_5 > (0 : ℤ))) ∨ ((H1 = (6 : ℤ)) ∧ (E1_6 > (0 : ℤ))) ∨ ((H1 = (7 : ℤ)) ∧ (E1_7 > (0 : ℤ))) ∨ ((H1 = (8 : ℤ)) ∧ (E1_8 > (0 : ℤ))) ∨ ((H1 = (9 : ℤ)) ∧ (E1_9 > (0 : ℤ)))))
    (c0108 : ((E1_1 > (0 : ℤ)) → ((L1 ≤ (1 : ℤ)) ∧ (H1 ≥ (1 : ℤ)))))
    (c0109 : ((E1_2 > (0 : ℤ)) → ((L1 ≤ (2 : ℤ)) ∧ (H1 ≥ (2 : ℤ)))))
    (c0110 : ((E1_3 > (0 : ℤ)) → ((L1 ≤ (3 : ℤ)) ∧ (H1 ≥ (3 : ℤ)))))
    (c0111 : ((E1_4 > (0 : ℤ)) → ((L1 ≤ (4 : ℤ)) ∧ (H1 ≥ (4 : ℤ)))))
    (c0112 : ((E1_5 > (0 : ℤ)) → ((L1 ≤ (5 : ℤ)) ∧ (H1 ≥ (5 : ℤ)))))
    (c0113 : ((E1_6 > (0 : ℤ)) → ((L1 ≤ (6 : ℤ)) ∧ (H1 ≥ (6 : ℤ)))))
    (c0114 : ((E1_7 > (0 : ℤ)) → ((L1 ≤ (7 : ℤ)) ∧ (H1 ≥ (7 : ℤ)))))
    (c0115 : ((E1_8 > (0 : ℤ)) → ((L1 ≤ (8 : ℤ)) ∧ (H1 ≥ (8 : ℤ)))))
    (c0116 : ((E1_9 > (0 : ℤ)) → ((L1 ≤ (9 : ℤ)) ∧ (H1 ≥ (9 : ℤ)))))
    (c0117 : (h2_0 = (((E1_0 + E1_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0118 : (h2_1 = (((E1_1 + E1_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0119 : (h2_2 = (((E1_2 + E1_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0120 : (h2_3 = (((E1_3 + E1_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0121 : (h2_4 = (((E1_4 + E1_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0122 : (h2_5 = (((E1_5 + E1_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0123 : (h2_6 = (((E1_6 + E1_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0124 : (h2_7 = (((E1_7 + E1_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0125 : (h2_8 = (((E1_8 + E1_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0126 : (h2_9 = (((E1_9 + E1_0) + center1) + ((((if (((10 : ℤ) - H1) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0127 : (K2_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((0 : ℤ) + h2_0)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((0 : ℤ) + h2_0) + h2_1)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0128 : (K2_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((0 : ℤ) + h2_0) + h2_1)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0129 : (K2_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0130 : (K2_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0131 : (K2_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0132 : (K2_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0133 : (K2_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0134 : (K2_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0135 : (K2_9 = (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0136 : ((0 : ℤ) = K2_10))
    (c0137 : (E2_0 = (0 : ℤ)))
    (c0138 : (E2_1 = (max (K2_1 - K2_2) (0 : ℤ))))
    (c0139 : (E2_2 = (max (K2_2 - K2_3) (0 : ℤ))))
    (c0140 : (E2_3 = (max (K2_3 - K2_4) (0 : ℤ))))
    (c0141 : (E2_4 = (max (K2_4 - K2_5) (0 : ℤ))))
    (c0142 : (E2_5 = (max (K2_5 - K2_6) (0 : ℤ))))
    (c0143 : (E2_6 = (max (K2_6 - K2_7) (0 : ℤ))))
    (c0144 : (E2_7 = (max (K2_7 - K2_8) (0 : ℤ))))
    (c0145 : (E2_8 = (max (K2_8 - K2_9) (0 : ℤ))))
    (c0146 : (E2_9 = (max (K2_9 - K2_10) (0 : ℤ))))
    (c0147 : (center2 = (max (n - ((2 : ℤ) * (E2_0 + E2_1 + E2_2 + E2_3 + E2_4 + E2_5 + E2_6 + E2_7 + E2_8 + E2_9))) (0 : ℤ))))
    (c0148 : (L2 ≥ (1 : ℤ)))
    (c0149 : (L2 ≤ H2))
    (c0150 : (H2 ≤ (9 : ℤ)))
    (c0151 : (((L2 = (1 : ℤ)) ∧ (E2_1 > (0 : ℤ))) ∨ ((L2 = (2 : ℤ)) ∧ (E2_2 > (0 : ℤ))) ∨ ((L2 = (3 : ℤ)) ∧ (E2_3 > (0 : ℤ))) ∨ ((L2 = (4 : ℤ)) ∧ (E2_4 > (0 : ℤ))) ∨ ((L2 = (5 : ℤ)) ∧ (E2_5 > (0 : ℤ))) ∨ ((L2 = (6 : ℤ)) ∧ (E2_6 > (0 : ℤ))) ∨ ((L2 = (7 : ℤ)) ∧ (E2_7 > (0 : ℤ))) ∨ ((L2 = (8 : ℤ)) ∧ (E2_8 > (0 : ℤ))) ∨ ((L2 = (9 : ℤ)) ∧ (E2_9 > (0 : ℤ)))))
    (c0152 : (((H2 = (1 : ℤ)) ∧ (E2_1 > (0 : ℤ))) ∨ ((H2 = (2 : ℤ)) ∧ (E2_2 > (0 : ℤ))) ∨ ((H2 = (3 : ℤ)) ∧ (E2_3 > (0 : ℤ))) ∨ ((H2 = (4 : ℤ)) ∧ (E2_4 > (0 : ℤ))) ∨ ((H2 = (5 : ℤ)) ∧ (E2_5 > (0 : ℤ))) ∨ ((H2 = (6 : ℤ)) ∧ (E2_6 > (0 : ℤ))) ∨ ((H2 = (7 : ℤ)) ∧ (E2_7 > (0 : ℤ))) ∨ ((H2 = (8 : ℤ)) ∧ (E2_8 > (0 : ℤ))) ∨ ((H2 = (9 : ℤ)) ∧ (E2_9 > (0 : ℤ)))))
    (c0153 : ((E2_1 > (0 : ℤ)) → ((L2 ≤ (1 : ℤ)) ∧ (H2 ≥ (1 : ℤ)))))
    (c0154 : ((E2_2 > (0 : ℤ)) → ((L2 ≤ (2 : ℤ)) ∧ (H2 ≥ (2 : ℤ)))))
    (c0155 : ((E2_3 > (0 : ℤ)) → ((L2 ≤ (3 : ℤ)) ∧ (H2 ≥ (3 : ℤ)))))
    (c0156 : ((E2_4 > (0 : ℤ)) → ((L2 ≤ (4 : ℤ)) ∧ (H2 ≥ (4 : ℤ)))))
    (c0157 : ((E2_5 > (0 : ℤ)) → ((L2 ≤ (5 : ℤ)) ∧ (H2 ≥ (5 : ℤ)))))
    (c0158 : ((E2_6 > (0 : ℤ)) → ((L2 ≤ (6 : ℤ)) ∧ (H2 ≥ (6 : ℤ)))))
    (c0159 : ((E2_7 > (0 : ℤ)) → ((L2 ≤ (7 : ℤ)) ∧ (H2 ≥ (7 : ℤ)))))
    (c0160 : ((E2_8 > (0 : ℤ)) → ((L2 ≤ (8 : ℤ)) ∧ (H2 ≥ (8 : ℤ)))))
    (c0161 : ((E2_9 > (0 : ℤ)) → ((L2 ≤ (9 : ℤ)) ∧ (H2 ≥ (9 : ℤ)))))
    (c0162 : (h0_0 = (((E2_0 + E2_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0163 : (h0_1 = (((E2_1 + E2_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0164 : (h0_2 = (((E2_2 + E2_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0165 : (h0_3 = (((E2_3 + E2_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0166 : (h0_4 = (((E2_4 + E2_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0167 : (h0_5 = (((E2_5 + E2_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0168 : (h0_6 = (((E2_6 + E2_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0169 : (h0_7 = (((E2_7 + E2_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0170 : (h0_8 = (((E2_8 + E2_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0171 : (h0_9 = (((E2_9 + E2_0) + center2) + ((((if (((10 : ℤ) - H2) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0172 : ((((h1_0 ≠ h0_0)) ∧ True) ∨ (((h1_1 ≠ h0_1)) ∧ True) ∨ (((h1_2 ≠ h0_2)) ∧ True) ∨ (((h1_3 ≠ h0_3)) ∧ True) ∨ (((h1_4 ≠ h0_4)) ∧ True) ∨ (((h1_5 ≠ h0_5)) ∧ True) ∨ (((h1_6 ≠ h0_6)) ∧ True) ∨ (((h1_7 ≠ h0_7)) ∧ True) ∨ (((h1_8 ≠ h0_8)) ∧ True) ∨ (((h1_9 ≠ h0_9)) ∧ True)))
    (c0173 : ((((h0_1 ≠ h0_8)) ∧ True) ∨ (((h0_2 ≠ h0_7)) ∧ True) ∨ (((h0_3 ≠ h0_6)) ∧ True) ∨ (((h0_4 ≠ h0_5)) ∧ True)))
    (c0174 : (h0_9 = (0 : ℤ)))
    (c0175 : (h1_9 = (0 : ℤ)))
    (c0176 : (h2_9 = (0 : ℤ)))
    (c0177 : (¬ (((h0_0 = (1 : ℤ)) ∧ (h0_2 = (0 : ℤ)) ∧ (h0_7 = (0 : ℤ)) ∧ (h0_9 = (0 : ℤ)) ∧ (h0_3 ≥ (1 : ℤ)) ∧ (h0_4 ≥ (2 : ℤ)) ∧ (h0_5 = (h0_4 - (1 : ℤ))) ∧ (h0_6 = (h0_3 + (1 : ℤ))) ∧ (h0_8 = (h0_1 + (1 : ℤ)))) ∨ ((h0_0 = (1 : ℤ)) ∧ (h0_4 = (0 : ℤ)) ∧ (h0_5 = (0 : ℤ)) ∧ (h0_9 = (0 : ℤ)) ∧ (h0_2 ≥ (2 : ℤ)) ∧ (h0_3 ≥ (1 : ℤ)) ∧ (h0_6 = h0_3) ∧ (h0_7 = (h0_2 - (1 : ℤ))) ∧ (h0_8 = (h0_1 + (2 : ℤ)))) ∨ ((h0_0 = (0 : ℤ)) ∧ (h0_1 = (0 : ℤ)) ∧ (h0_8 = (1 : ℤ)) ∧ (h0_9 = (0 : ℤ)) ∧ (h0_2 ≥ (2 : ℤ)) ∧ (h0_3 ≥ (1 : ℤ)) ∧ (h0_4 ≥ (1 : ℤ)) ∧ (h0_5 = h0_4) ∧ (h0_6 = (h0_3 + (1 : ℤ))) ∧ (h0_7 = (h0_2 - (2 : ℤ)))))))
    : False := by
  grind (splits := 1000) (liaSteps := 2000000) only [max_def, min_def]

end MathFleetW11.KaprekarCoverageResearch
/- End component: ClassifyEightArithmetic.lean. -/

/- Begin credited component: ClassifyEightApplication.inc.lean. -/
/-!
Conditional application of the exact 178-premise arithmetic theorem to Billy
Lubanski's recovered classification leaf. The raw theorem is an explicit
argument, not an axiom; this file proves only the adapter until that argument
has a kernel proof. The parent coverage bridge and mathematical provenance
remain credited to Billy Lubanski, Mapika, and the referenced Cryptokraken974
full proof archive.
-/
namespace MathFleetW11.KaprekarCoverageApplication
open Finset MathFleetW11.KaprekarThresholdAdapter
open MathFleetW11.KaprekarCoverage

set_option maxRecDepth 100000 in
def ClassifyEightRaw : Prop := ∀
    (E0_0 E0_1 E0_2 E0_3 E0_4 E0_5 E0_6 E0_7 : ℤ)
    (E0_8 E0_9 E1_0 E1_1 E1_2 E1_3 E1_4 E1_5 : ℤ)
    (E1_6 E1_7 E1_8 E1_9 E2_0 E2_1 E2_2 E2_3 : ℤ)
    (E2_4 E2_5 E2_6 E2_7 E2_8 E2_9 H0 H1 : ℤ)
    (H2 K0_1 K0_10 K0_2 K0_3 K0_4 K0_5 K0_6 : ℤ)
    (K0_7 K0_8 K0_9 K1_1 K1_10 K1_2 K1_3 K1_4 : ℤ)
    (K1_5 K1_6 K1_7 K1_8 K1_9 K2_1 K2_10 K2_2 : ℤ)
    (K2_3 K2_4 K2_5 K2_6 K2_7 K2_8 K2_9 L0 : ℤ)
    (L1 L2 center0 center1 center2 h0_0 h0_1 h0_2 : ℤ)
    (h0_3 h0_4 h0_5 h0_6 h0_7 h0_8 h0_9 h1_0 : ℤ)
    (h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 h1_8 : ℤ)
    (h1_9 h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 : ℤ)
    (h2_7 h2_8 h2_9 n : ℤ)
    (c0000 : (n ≥ (0 : ℤ)))
    (c0001 : (h0_0 ≥ (0 : ℤ)))
    (c0002 : (h0_1 ≥ (0 : ℤ)))
    (c0003 : (h0_2 ≥ (0 : ℤ)))
    (c0004 : (h0_3 ≥ (0 : ℤ)))
    (c0005 : (h0_4 ≥ (0 : ℤ)))
    (c0006 : (h0_5 ≥ (0 : ℤ)))
    (c0007 : (h0_6 ≥ (0 : ℤ)))
    (c0008 : (h0_7 ≥ (0 : ℤ)))
    (c0009 : (h0_8 ≥ (0 : ℤ)))
    (c0010 : (h0_9 ≥ (0 : ℤ)))
    (c0011 : ((h0_0 + h0_1 + h0_2 + h0_3 + h0_4 + h0_5 + h0_6 + h0_7 + h0_8 + h0_9) = n))
    (c0012 : (h0_0 ≤ (1 : ℤ)))
    (c0013 : (h1_0 ≥ (0 : ℤ)))
    (c0014 : (h1_1 ≥ (0 : ℤ)))
    (c0015 : (h1_2 ≥ (0 : ℤ)))
    (c0016 : (h1_3 ≥ (0 : ℤ)))
    (c0017 : (h1_4 ≥ (0 : ℤ)))
    (c0018 : (h1_5 ≥ (0 : ℤ)))
    (c0019 : (h1_6 ≥ (0 : ℤ)))
    (c0020 : (h1_7 ≥ (0 : ℤ)))
    (c0021 : (h1_8 ≥ (0 : ℤ)))
    (c0022 : (h1_9 ≥ (0 : ℤ)))
    (c0023 : ((h1_0 + h1_1 + h1_2 + h1_3 + h1_4 + h1_5 + h1_6 + h1_7 + h1_8 + h1_9) = n))
    (c0024 : (h1_0 ≤ (1 : ℤ)))
    (c0025 : (h2_0 ≥ (0 : ℤ)))
    (c0026 : (h2_1 ≥ (0 : ℤ)))
    (c0027 : (h2_2 ≥ (0 : ℤ)))
    (c0028 : (h2_3 ≥ (0 : ℤ)))
    (c0029 : (h2_4 ≥ (0 : ℤ)))
    (c0030 : (h2_5 ≥ (0 : ℤ)))
    (c0031 : (h2_6 ≥ (0 : ℤ)))
    (c0032 : (h2_7 ≥ (0 : ℤ)))
    (c0033 : (h2_8 ≥ (0 : ℤ)))
    (c0034 : (h2_9 ≥ (0 : ℤ)))
    (c0035 : ((h2_0 + h2_1 + h2_2 + h2_3 + h2_4 + h2_5 + h2_6 + h2_7 + h2_8 + h2_9) = n))
    (c0036 : (h2_0 ≤ (1 : ℤ)))
    (c0037 : (K0_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((0 : ℤ) + h0_0)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((0 : ℤ) + h0_0) + h0_1)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0038 : (K0_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((0 : ℤ) + h0_0) + h0_1)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0039 : (K0_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((0 : ℤ) + h0_0) + h0_1) + h0_2)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0040 : (K0_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0041 : (K0_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0042 : (K0_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0043 : (K0_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min ((((0 : ℤ) + h0_0) + h0_1) + h0_2) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0044 : (K0_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - (((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7)))) (min (((0 : ℤ) + h0_0) + h0_1) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0045 : (K0_9 = (max (0 : ℤ) (min ((0 : ℤ) + h0_0) (n - ((((((((((0 : ℤ) + h0_0) + h0_1) + h0_2) + h0_3) + h0_4) + h0_5) + h0_6) + h0_7) + h0_8))))))
    (c0046 : ((0 : ℤ) = K0_10))
    (c0047 : (E0_0 = (0 : ℤ)))
    (c0048 : (E0_1 = (max (K0_1 - K0_2) (0 : ℤ))))
    (c0049 : (E0_2 = (max (K0_2 - K0_3) (0 : ℤ))))
    (c0050 : (E0_3 = (max (K0_3 - K0_4) (0 : ℤ))))
    (c0051 : (E0_4 = (max (K0_4 - K0_5) (0 : ℤ))))
    (c0052 : (E0_5 = (max (K0_5 - K0_6) (0 : ℤ))))
    (c0053 : (E0_6 = (max (K0_6 - K0_7) (0 : ℤ))))
    (c0054 : (E0_7 = (max (K0_7 - K0_8) (0 : ℤ))))
    (c0055 : (E0_8 = (max (K0_8 - K0_9) (0 : ℤ))))
    (c0056 : (E0_9 = (max (K0_9 - K0_10) (0 : ℤ))))
    (c0057 : (center0 = (max (n - ((2 : ℤ) * (E0_0 + E0_1 + E0_2 + E0_3 + E0_4 + E0_5 + E0_6 + E0_7 + E0_8 + E0_9))) (0 : ℤ))))
    (c0058 : (L0 ≥ (1 : ℤ)))
    (c0059 : (L0 ≤ H0))
    (c0060 : (H0 ≤ (9 : ℤ)))
    (c0061 : (((L0 = (1 : ℤ)) ∧ (E0_1 > (0 : ℤ))) ∨ ((L0 = (2 : ℤ)) ∧ (E0_2 > (0 : ℤ))) ∨ ((L0 = (3 : ℤ)) ∧ (E0_3 > (0 : ℤ))) ∨ ((L0 = (4 : ℤ)) ∧ (E0_4 > (0 : ℤ))) ∨ ((L0 = (5 : ℤ)) ∧ (E0_5 > (0 : ℤ))) ∨ ((L0 = (6 : ℤ)) ∧ (E0_6 > (0 : ℤ))) ∨ ((L0 = (7 : ℤ)) ∧ (E0_7 > (0 : ℤ))) ∨ ((L0 = (8 : ℤ)) ∧ (E0_8 > (0 : ℤ))) ∨ ((L0 = (9 : ℤ)) ∧ (E0_9 > (0 : ℤ)))))
    (c0062 : (((H0 = (1 : ℤ)) ∧ (E0_1 > (0 : ℤ))) ∨ ((H0 = (2 : ℤ)) ∧ (E0_2 > (0 : ℤ))) ∨ ((H0 = (3 : ℤ)) ∧ (E0_3 > (0 : ℤ))) ∨ ((H0 = (4 : ℤ)) ∧ (E0_4 > (0 : ℤ))) ∨ ((H0 = (5 : ℤ)) ∧ (E0_5 > (0 : ℤ))) ∨ ((H0 = (6 : ℤ)) ∧ (E0_6 > (0 : ℤ))) ∨ ((H0 = (7 : ℤ)) ∧ (E0_7 > (0 : ℤ))) ∨ ((H0 = (8 : ℤ)) ∧ (E0_8 > (0 : ℤ))) ∨ ((H0 = (9 : ℤ)) ∧ (E0_9 > (0 : ℤ)))))
    (c0063 : ((E0_1 > (0 : ℤ)) → ((L0 ≤ (1 : ℤ)) ∧ (H0 ≥ (1 : ℤ)))))
    (c0064 : ((E0_2 > (0 : ℤ)) → ((L0 ≤ (2 : ℤ)) ∧ (H0 ≥ (2 : ℤ)))))
    (c0065 : ((E0_3 > (0 : ℤ)) → ((L0 ≤ (3 : ℤ)) ∧ (H0 ≥ (3 : ℤ)))))
    (c0066 : ((E0_4 > (0 : ℤ)) → ((L0 ≤ (4 : ℤ)) ∧ (H0 ≥ (4 : ℤ)))))
    (c0067 : ((E0_5 > (0 : ℤ)) → ((L0 ≤ (5 : ℤ)) ∧ (H0 ≥ (5 : ℤ)))))
    (c0068 : ((E0_6 > (0 : ℤ)) → ((L0 ≤ (6 : ℤ)) ∧ (H0 ≥ (6 : ℤ)))))
    (c0069 : ((E0_7 > (0 : ℤ)) → ((L0 ≤ (7 : ℤ)) ∧ (H0 ≥ (7 : ℤ)))))
    (c0070 : ((E0_8 > (0 : ℤ)) → ((L0 ≤ (8 : ℤ)) ∧ (H0 ≥ (8 : ℤ)))))
    (c0071 : ((E0_9 > (0 : ℤ)) → ((L0 ≤ (9 : ℤ)) ∧ (H0 ≥ (9 : ℤ)))))
    (c0072 : (h1_0 = (((E0_0 + E0_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0073 : (h1_1 = (((E0_1 + E0_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0074 : (h1_2 = (((E0_2 + E0_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0075 : (h1_3 = (((E0_3 + E0_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0076 : (h1_4 = (((E0_4 + E0_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0077 : (h1_5 = (((E0_5 + E0_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0078 : (h1_6 = (((E0_6 + E0_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0079 : (h1_7 = (((E0_7 + E0_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0080 : (h1_8 = (((E0_8 + E0_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H0) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0081 : (h1_9 = (((E0_9 + E0_0) + center0) + ((((if (((10 : ℤ) - H0) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H0) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L0 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L0 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0082 : (K1_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((0 : ℤ) + h1_0)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((0 : ℤ) + h1_0) + h1_1)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0083 : (K1_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((0 : ℤ) + h1_0) + h1_1)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0084 : (K1_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((0 : ℤ) + h1_0) + h1_1) + h1_2)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0085 : (K1_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0086 : (K1_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0087 : (K1_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0088 : (K1_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min ((((0 : ℤ) + h1_0) + h1_1) + h1_2) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0089 : (K1_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - (((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7)))) (min (((0 : ℤ) + h1_0) + h1_1) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0090 : (K1_9 = (max (0 : ℤ) (min ((0 : ℤ) + h1_0) (n - ((((((((((0 : ℤ) + h1_0) + h1_1) + h1_2) + h1_3) + h1_4) + h1_5) + h1_6) + h1_7) + h1_8))))))
    (c0091 : ((0 : ℤ) = K1_10))
    (c0092 : (E1_0 = (0 : ℤ)))
    (c0093 : (E1_1 = (max (K1_1 - K1_2) (0 : ℤ))))
    (c0094 : (E1_2 = (max (K1_2 - K1_3) (0 : ℤ))))
    (c0095 : (E1_3 = (max (K1_3 - K1_4) (0 : ℤ))))
    (c0096 : (E1_4 = (max (K1_4 - K1_5) (0 : ℤ))))
    (c0097 : (E1_5 = (max (K1_5 - K1_6) (0 : ℤ))))
    (c0098 : (E1_6 = (max (K1_6 - K1_7) (0 : ℤ))))
    (c0099 : (E1_7 = (max (K1_7 - K1_8) (0 : ℤ))))
    (c0100 : (E1_8 = (max (K1_8 - K1_9) (0 : ℤ))))
    (c0101 : (E1_9 = (max (K1_9 - K1_10) (0 : ℤ))))
    (c0102 : (center1 = (max (n - ((2 : ℤ) * (E1_0 + E1_1 + E1_2 + E1_3 + E1_4 + E1_5 + E1_6 + E1_7 + E1_8 + E1_9))) (0 : ℤ))))
    (c0103 : (L1 ≥ (1 : ℤ)))
    (c0104 : (L1 ≤ H1))
    (c0105 : (H1 ≤ (9 : ℤ)))
    (c0106 : (((L1 = (1 : ℤ)) ∧ (E1_1 > (0 : ℤ))) ∨ ((L1 = (2 : ℤ)) ∧ (E1_2 > (0 : ℤ))) ∨ ((L1 = (3 : ℤ)) ∧ (E1_3 > (0 : ℤ))) ∨ ((L1 = (4 : ℤ)) ∧ (E1_4 > (0 : ℤ))) ∨ ((L1 = (5 : ℤ)) ∧ (E1_5 > (0 : ℤ))) ∨ ((L1 = (6 : ℤ)) ∧ (E1_6 > (0 : ℤ))) ∨ ((L1 = (7 : ℤ)) ∧ (E1_7 > (0 : ℤ))) ∨ ((L1 = (8 : ℤ)) ∧ (E1_8 > (0 : ℤ))) ∨ ((L1 = (9 : ℤ)) ∧ (E1_9 > (0 : ℤ)))))
    (c0107 : (((H1 = (1 : ℤ)) ∧ (E1_1 > (0 : ℤ))) ∨ ((H1 = (2 : ℤ)) ∧ (E1_2 > (0 : ℤ))) ∨ ((H1 = (3 : ℤ)) ∧ (E1_3 > (0 : ℤ))) ∨ ((H1 = (4 : ℤ)) ∧ (E1_4 > (0 : ℤ))) ∨ ((H1 = (5 : ℤ)) ∧ (E1_5 > (0 : ℤ))) ∨ ((H1 = (6 : ℤ)) ∧ (E1_6 > (0 : ℤ))) ∨ ((H1 = (7 : ℤ)) ∧ (E1_7 > (0 : ℤ))) ∨ ((H1 = (8 : ℤ)) ∧ (E1_8 > (0 : ℤ))) ∨ ((H1 = (9 : ℤ)) ∧ (E1_9 > (0 : ℤ)))))
    (c0108 : ((E1_1 > (0 : ℤ)) → ((L1 ≤ (1 : ℤ)) ∧ (H1 ≥ (1 : ℤ)))))
    (c0109 : ((E1_2 > (0 : ℤ)) → ((L1 ≤ (2 : ℤ)) ∧ (H1 ≥ (2 : ℤ)))))
    (c0110 : ((E1_3 > (0 : ℤ)) → ((L1 ≤ (3 : ℤ)) ∧ (H1 ≥ (3 : ℤ)))))
    (c0111 : ((E1_4 > (0 : ℤ)) → ((L1 ≤ (4 : ℤ)) ∧ (H1 ≥ (4 : ℤ)))))
    (c0112 : ((E1_5 > (0 : ℤ)) → ((L1 ≤ (5 : ℤ)) ∧ (H1 ≥ (5 : ℤ)))))
    (c0113 : ((E1_6 > (0 : ℤ)) → ((L1 ≤ (6 : ℤ)) ∧ (H1 ≥ (6 : ℤ)))))
    (c0114 : ((E1_7 > (0 : ℤ)) → ((L1 ≤ (7 : ℤ)) ∧ (H1 ≥ (7 : ℤ)))))
    (c0115 : ((E1_8 > (0 : ℤ)) → ((L1 ≤ (8 : ℤ)) ∧ (H1 ≥ (8 : ℤ)))))
    (c0116 : ((E1_9 > (0 : ℤ)) → ((L1 ≤ (9 : ℤ)) ∧ (H1 ≥ (9 : ℤ)))))
    (c0117 : (h2_0 = (((E1_0 + E1_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0118 : (h2_1 = (((E1_1 + E1_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0119 : (h2_2 = (((E1_2 + E1_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0120 : (h2_3 = (((E1_3 + E1_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0121 : (h2_4 = (((E1_4 + E1_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0122 : (h2_5 = (((E1_5 + E1_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0123 : (h2_6 = (((E1_6 + E1_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0124 : (h2_7 = (((E1_7 + E1_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0125 : (h2_8 = (((E1_8 + E1_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H1) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0126 : (h2_9 = (((E1_9 + E1_0) + center1) + ((((if (((10 : ℤ) - H1) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H1) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L1 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L1 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0127 : (K2_1 = (max (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((0 : ℤ) + h2_0)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((0 : ℤ) + h2_0) + h2_1)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0128 : (K2_2 = (max (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((0 : ℤ) + h2_0) + h2_1)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0129 : (K2_3 = (max (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((0 : ℤ) + h2_0) + h2_1) + h2_2)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0130 : (K2_4 = (max (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0131 : (K2_5 = (max (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0132 : (K2_6 = (max (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0133 : (K2_7 = (max (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min ((((0 : ℤ) + h2_0) + h2_1) + h2_2) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0134 : (K2_8 = (max (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - (((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7)))) (min (((0 : ℤ) + h2_0) + h2_1) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0135 : (K2_9 = (max (0 : ℤ) (min ((0 : ℤ) + h2_0) (n - ((((((((((0 : ℤ) + h2_0) + h2_1) + h2_2) + h2_3) + h2_4) + h2_5) + h2_6) + h2_7) + h2_8))))))
    (c0136 : ((0 : ℤ) = K2_10))
    (c0137 : (E2_0 = (0 : ℤ)))
    (c0138 : (E2_1 = (max (K2_1 - K2_2) (0 : ℤ))))
    (c0139 : (E2_2 = (max (K2_2 - K2_3) (0 : ℤ))))
    (c0140 : (E2_3 = (max (K2_3 - K2_4) (0 : ℤ))))
    (c0141 : (E2_4 = (max (K2_4 - K2_5) (0 : ℤ))))
    (c0142 : (E2_5 = (max (K2_5 - K2_6) (0 : ℤ))))
    (c0143 : (E2_6 = (max (K2_6 - K2_7) (0 : ℤ))))
    (c0144 : (E2_7 = (max (K2_7 - K2_8) (0 : ℤ))))
    (c0145 : (E2_8 = (max (K2_8 - K2_9) (0 : ℤ))))
    (c0146 : (E2_9 = (max (K2_9 - K2_10) (0 : ℤ))))
    (c0147 : (center2 = (max (n - ((2 : ℤ) * (E2_0 + E2_1 + E2_2 + E2_3 + E2_4 + E2_5 + E2_6 + E2_7 + E2_8 + E2_9))) (0 : ℤ))))
    (c0148 : (L2 ≥ (1 : ℤ)))
    (c0149 : (L2 ≤ H2))
    (c0150 : (H2 ≤ (9 : ℤ)))
    (c0151 : (((L2 = (1 : ℤ)) ∧ (E2_1 > (0 : ℤ))) ∨ ((L2 = (2 : ℤ)) ∧ (E2_2 > (0 : ℤ))) ∨ ((L2 = (3 : ℤ)) ∧ (E2_3 > (0 : ℤ))) ∨ ((L2 = (4 : ℤ)) ∧ (E2_4 > (0 : ℤ))) ∨ ((L2 = (5 : ℤ)) ∧ (E2_5 > (0 : ℤ))) ∨ ((L2 = (6 : ℤ)) ∧ (E2_6 > (0 : ℤ))) ∨ ((L2 = (7 : ℤ)) ∧ (E2_7 > (0 : ℤ))) ∨ ((L2 = (8 : ℤ)) ∧ (E2_8 > (0 : ℤ))) ∨ ((L2 = (9 : ℤ)) ∧ (E2_9 > (0 : ℤ)))))
    (c0152 : (((H2 = (1 : ℤ)) ∧ (E2_1 > (0 : ℤ))) ∨ ((H2 = (2 : ℤ)) ∧ (E2_2 > (0 : ℤ))) ∨ ((H2 = (3 : ℤ)) ∧ (E2_3 > (0 : ℤ))) ∨ ((H2 = (4 : ℤ)) ∧ (E2_4 > (0 : ℤ))) ∨ ((H2 = (5 : ℤ)) ∧ (E2_5 > (0 : ℤ))) ∨ ((H2 = (6 : ℤ)) ∧ (E2_6 > (0 : ℤ))) ∨ ((H2 = (7 : ℤ)) ∧ (E2_7 > (0 : ℤ))) ∨ ((H2 = (8 : ℤ)) ∧ (E2_8 > (0 : ℤ))) ∨ ((H2 = (9 : ℤ)) ∧ (E2_9 > (0 : ℤ)))))
    (c0153 : ((E2_1 > (0 : ℤ)) → ((L2 ≤ (1 : ℤ)) ∧ (H2 ≥ (1 : ℤ)))))
    (c0154 : ((E2_2 > (0 : ℤ)) → ((L2 ≤ (2 : ℤ)) ∧ (H2 ≥ (2 : ℤ)))))
    (c0155 : ((E2_3 > (0 : ℤ)) → ((L2 ≤ (3 : ℤ)) ∧ (H2 ≥ (3 : ℤ)))))
    (c0156 : ((E2_4 > (0 : ℤ)) → ((L2 ≤ (4 : ℤ)) ∧ (H2 ≥ (4 : ℤ)))))
    (c0157 : ((E2_5 > (0 : ℤ)) → ((L2 ≤ (5 : ℤ)) ∧ (H2 ≥ (5 : ℤ)))))
    (c0158 : ((E2_6 > (0 : ℤ)) → ((L2 ≤ (6 : ℤ)) ∧ (H2 ≥ (6 : ℤ)))))
    (c0159 : ((E2_7 > (0 : ℤ)) → ((L2 ≤ (7 : ℤ)) ∧ (H2 ≥ (7 : ℤ)))))
    (c0160 : ((E2_8 > (0 : ℤ)) → ((L2 ≤ (8 : ℤ)) ∧ (H2 ≥ (8 : ℤ)))))
    (c0161 : ((E2_9 > (0 : ℤ)) → ((L2 ≤ (9 : ℤ)) ∧ (H2 ≥ (9 : ℤ)))))
    (c0162 : (h0_0 = (((E2_0 + E2_9) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0163 : (h0_1 = (((E2_1 + E2_8) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0164 : (h0_2 = (((E2_2 + E2_7) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (2 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0165 : (h0_3 = (((E2_3 + E2_6) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (3 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0166 : (h0_4 = (((E2_4 + E2_5) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (4 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0167 : (h0_5 = (((E2_5 + E2_4) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (5 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0168 : (h0_6 = (((E2_6 + E2_3) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (6 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0169 : (h0_7 = (((E2_7 + E2_2) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (7 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0170 : (h0_8 = (((E2_8 + E2_1) + (0 : ℤ)) + ((((if (((10 : ℤ) - H2) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (8 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0171 : (h0_9 = (((E2_9 + E2_0) + center2) + ((((if (((10 : ℤ) - H2) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ)) - (if (((9 : ℤ) - H2) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((L2 - (1 : ℤ)) = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))) - (if (L2 = (9 : ℤ)) then (1 : ℤ) else (0 : ℤ))))))
    (c0172 : ((((h1_0 ≠ h0_0)) ∧ True) ∨ (((h1_1 ≠ h0_1)) ∧ True) ∨ (((h1_2 ≠ h0_2)) ∧ True) ∨ (((h1_3 ≠ h0_3)) ∧ True) ∨ (((h1_4 ≠ h0_4)) ∧ True) ∨ (((h1_5 ≠ h0_5)) ∧ True) ∨ (((h1_6 ≠ h0_6)) ∧ True) ∨ (((h1_7 ≠ h0_7)) ∧ True) ∨ (((h1_8 ≠ h0_8)) ∧ True) ∨ (((h1_9 ≠ h0_9)) ∧ True)))
    (c0173 : ((((h0_1 ≠ h0_8)) ∧ True) ∨ (((h0_2 ≠ h0_7)) ∧ True) ∨ (((h0_3 ≠ h0_6)) ∧ True) ∨ (((h0_4 ≠ h0_5)) ∧ True)))
    (c0174 : (h0_9 = (0 : ℤ)))
    (c0175 : (h1_9 = (0 : ℤ)))
    (c0176 : (h2_9 = (0 : ℤ)))
    (c0177 : (¬ (((h0_0 = (1 : ℤ)) ∧ (h0_2 = (0 : ℤ)) ∧ (h0_7 = (0 : ℤ)) ∧ (h0_9 = (0 : ℤ)) ∧ (h0_3 ≥ (1 : ℤ)) ∧ (h0_4 ≥ (2 : ℤ)) ∧ (h0_5 = (h0_4 - (1 : ℤ))) ∧ (h0_6 = (h0_3 + (1 : ℤ))) ∧ (h0_8 = (h0_1 + (1 : ℤ)))) ∨ ((h0_0 = (1 : ℤ)) ∧ (h0_4 = (0 : ℤ)) ∧ (h0_5 = (0 : ℤ)) ∧ (h0_9 = (0 : ℤ)) ∧ (h0_2 ≥ (2 : ℤ)) ∧ (h0_3 ≥ (1 : ℤ)) ∧ (h0_6 = h0_3) ∧ (h0_7 = (h0_2 - (1 : ℤ))) ∧ (h0_8 = (h0_1 + (2 : ℤ)))) ∨ ((h0_0 = (0 : ℤ)) ∧ (h0_1 = (0 : ℤ)) ∧ (h0_8 = (1 : ℤ)) ∧ (h0_9 = (0 : ℤ)) ∧ (h0_2 ≥ (2 : ℤ)) ∧ (h0_3 ≥ (1 : ℤ)) ∧ (h0_4 ≥ (1 : ℤ)) ∧ (h0_5 = h0_4) ∧ (h0_6 = (h0_3 + (1 : ℤ))) ∧ (h0_7 = (h0_2 - (2 : ℤ)))))))
    , False

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem classify_of_raw (raw : ClassifyEightRaw) (n : ℕ) (h k l : Fin 10 → ℕ)
    (wh : (∑ j, h j)=n) (wk : (∑ j, k j)=n) (wl : (∑ j, l j)=n)
    (zh : h 0≤1) (zk : k 0≤1) (zl : l 0≤1)
    (ehk : Edge n h k) (ekl : Edge n k l) (elh : Edge n l h)
    (ne : k≠h) (ub : ¬(h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5))
    (nh : h 9=0) (nk : k 9=0) (nl : l 9=0) : ∃ a b c : ℕ,
      h=![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0] ∨
      h=![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0] ∨
      h=![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0] := by
  classical
  obtain ⟨L0,H0,lo0,hi0,supp0,out0⟩ := ehk
  obtain ⟨L1,H1,lo1,hi1,supp1,out1⟩ := ekl
  obtain ⟨L2,H2,lo2,hi2,supp2,out2⟩ := elh
  have p0 := phase_facts n h k L0 H0 wh lo0 hi0 supp0 out0
  have p1 := phase_facts n k l L1 H1 wk lo1 hi1 supp1 out1
  have p2 := phase_facts n l h L2 H2 wl lo2 hi2 supp2 out2
  apply knownFamily_witness h
  apply knownFamily_nat_of_int h
  by_contra nf
  have w0nat : h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9=n := by
    simpa [Fin.sum_univ_succ, add_assoc] using wh
  have w0int : (h 0 : ℤ) + (h 1 : ℤ) + (h 2 : ℤ) + (h 3 : ℤ) + (h 4 : ℤ) + (h 5 : ℤ) + (h 6 : ℤ) + (h 7 : ℤ) + (h 8 : ℤ) + (h 9 : ℤ)=(n : ℤ) := by exact_mod_cast w0nat
  have w1nat : k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7 + k 8 + k 9=n := by
    simpa [Fin.sum_univ_succ, add_assoc] using wk
  have w1int : (k 0 : ℤ) + (k 1 : ℤ) + (k 2 : ℤ) + (k 3 : ℤ) + (k 4 : ℤ) + (k 5 : ℤ) + (k 6 : ℤ) + (k 7 : ℤ) + (k 8 : ℤ) + (k 9 : ℤ)=(n : ℤ) := by exact_mod_cast w1nat
  have w2nat : l 0 + l 1 + l 2 + l 3 + l 4 + l 5 + l 6 + l 7 + l 8 + l 9=n := by
    simpa [Fin.sum_univ_succ, add_assoc] using wl
  have w2int : (l 0 : ℤ) + (l 1 : ℤ) + (l 2 : ℤ) + (l 3 : ℤ) + (l 4 : ℤ) + (l 5 : ℤ) + (l 6 : ℤ) + (l 7 : ℤ) + (l 8 : ℤ) + (l 9 : ℤ)=(n : ℤ) := by exact_mod_cast w2nat
  have neInt : (((((k 0 : ℤ) ≠ (h 0 : ℤ))) ∧ True) ∨ ((((k 1 : ℤ) ≠ (h 1 : ℤ))) ∧ True) ∨ ((((k 2 : ℤ) ≠ (h 2 : ℤ))) ∧ True) ∨ ((((k 3 : ℤ) ≠ (h 3 : ℤ))) ∧ True) ∨ ((((k 4 : ℤ) ≠ (h 4 : ℤ))) ∧ True) ∨ ((((k 5 : ℤ) ≠ (h 5 : ℤ))) ∧ True) ∨ ((((k 6 : ℤ) ≠ (h 6 : ℤ))) ∧ True) ∨ ((((k 7 : ℤ) ≠ (h 7 : ℤ))) ∧ True) ∨ ((((k 8 : ℤ) ≠ (h 8 : ℤ))) ∧ True) ∨ ((((k 9 : ℤ) ≠ (h 9 : ℤ))) ∧ True)) := by
    by_contra heq
    simp only [and_true, not_or, not_not] at heq
    rcases heq with ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩
    apply ne
    funext i
    fin_cases i
    · change k 0=h 0; exact_mod_cast e0
    · change k 1=h 1; exact_mod_cast e1
    · change k 2=h 2; exact_mod_cast e2
    · change k 3=h 3; exact_mod_cast e3
    · change k 4=h 4; exact_mod_cast e4
    · change k 5=h 5; exact_mod_cast e5
    · change k 6=h 6; exact_mod_cast e6
    · change k 7=h 7; exact_mod_cast e7
    · change k 8=h 8; exact_mod_cast e8
    · change k 9=h 9; exact_mod_cast e9
  have ubInt : (((((h 1 : ℤ) ≠ (h 8 : ℤ))) ∧ True) ∨ ((((h 2 : ℤ) ≠ (h 7 : ℤ))) ∧ True) ∨ ((((h 3 : ℤ) ≠ (h 6 : ℤ))) ∧ True) ∨ ((((h 4 : ℤ) ≠ (h 5 : ℤ))) ∧ True)) := by
    by_contra heq
    simp only [and_true, not_or, not_not] at heq
    rcases heq with ⟨e1,e2,e3,e4⟩
    apply ub
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2,
      by exact_mod_cast e3, by exact_mod_cast e4⟩
  have nfInt : (¬ ((((h 0 : ℤ) = (1 : ℤ)) ∧ ((h 2 : ℤ) = (0 : ℤ)) ∧ ((h 7 : ℤ) = (0 : ℤ)) ∧ ((h 9 : ℤ) = (0 : ℤ)) ∧ ((h 3 : ℤ) ≥ (1 : ℤ)) ∧ ((h 4 : ℤ) ≥ (2 : ℤ)) ∧ ((h 5 : ℤ) = ((h 4 : ℤ) - (1 : ℤ))) ∧ ((h 6 : ℤ) = ((h 3 : ℤ) + (1 : ℤ))) ∧ ((h 8 : ℤ) = ((h 1 : ℤ) + (1 : ℤ)))) ∨ (((h 0 : ℤ) = (1 : ℤ)) ∧ ((h 4 : ℤ) = (0 : ℤ)) ∧ ((h 5 : ℤ) = (0 : ℤ)) ∧ ((h 9 : ℤ) = (0 : ℤ)) ∧ ((h 2 : ℤ) ≥ (2 : ℤ)) ∧ ((h 3 : ℤ) ≥ (1 : ℤ)) ∧ ((h 6 : ℤ) = (h 3 : ℤ)) ∧ ((h 7 : ℤ) = ((h 2 : ℤ) - (1 : ℤ))) ∧ ((h 8 : ℤ) = ((h 1 : ℤ) + (2 : ℤ)))) ∨ (((h 0 : ℤ) = (0 : ℤ)) ∧ ((h 1 : ℤ) = (0 : ℤ)) ∧ ((h 8 : ℤ) = (1 : ℤ)) ∧ ((h 9 : ℤ) = (0 : ℤ)) ∧ ((h 2 : ℤ) ≥ (2 : ℤ)) ∧ ((h 3 : ℤ) ≥ (1 : ℤ)) ∧ ((h 4 : ℤ) ≥ (1 : ℤ)) ∧ ((h 5 : ℤ) = (h 4 : ℤ)) ∧ ((h 6 : ℤ) = ((h 3 : ℤ) + (1 : ℤ))) ∧ ((h 7 : ℤ) = ((h 2 : ℤ) - (2 : ℤ)))))) := by
    dsimp only [KnownFamilyInt] at nf
    simpa only [and_assoc] using nf
  exact raw
    (E0_0 := (E h 0 : ℤ))
    (E0_1 := (E h 1 : ℤ))
    (E0_2 := (E h 2 : ℤ))
    (E0_3 := (E h 3 : ℤ))
    (E0_4 := (E h 4 : ℤ))
    (E0_5 := (E h 5 : ℤ))
    (E0_6 := (E h 6 : ℤ))
    (E0_7 := (E h 7 : ℤ))
    (E0_8 := (E h 8 : ℤ))
    (E0_9 := (E h 9 : ℤ))
    (E1_0 := (E k 0 : ℤ))
    (E1_1 := (E k 1 : ℤ))
    (E1_2 := (E k 2 : ℤ))
    (E1_3 := (E k 3 : ℤ))
    (E1_4 := (E k 4 : ℤ))
    (E1_5 := (E k 5 : ℤ))
    (E1_6 := (E k 6 : ℤ))
    (E1_7 := (E k 7 : ℤ))
    (E1_8 := (E k 8 : ℤ))
    (E1_9 := (E k 9 : ℤ))
    (E2_0 := (E l 0 : ℤ))
    (E2_1 := (E l 1 : ℤ))
    (E2_2 := (E l 2 : ℤ))
    (E2_3 := (E l 3 : ℤ))
    (E2_4 := (E l 4 : ℤ))
    (E2_5 := (E l 5 : ℤ))
    (E2_6 := (E l 6 : ℤ))
    (E2_7 := (E l 7 : ℤ))
    (E2_8 := (E l 8 : ℤ))
    (E2_9 := (E l 9 : ℤ))
    (H0 := (H0 : ℤ))
    (H1 := (H1 : ℤ))
    (H2 := (H2 : ℤ))
    (K0_1 := (K h 1 : ℤ))
    (K0_10 := (K h 10 : ℤ))
    (K0_2 := (K h 2 : ℤ))
    (K0_3 := (K h 3 : ℤ))
    (K0_4 := (K h 4 : ℤ))
    (K0_5 := (K h 5 : ℤ))
    (K0_6 := (K h 6 : ℤ))
    (K0_7 := (K h 7 : ℤ))
    (K0_8 := (K h 8 : ℤ))
    (K0_9 := (K h 9 : ℤ))
    (K1_1 := (K k 1 : ℤ))
    (K1_10 := (K k 10 : ℤ))
    (K1_2 := (K k 2 : ℤ))
    (K1_3 := (K k 3 : ℤ))
    (K1_4 := (K k 4 : ℤ))
    (K1_5 := (K k 5 : ℤ))
    (K1_6 := (K k 6 : ℤ))
    (K1_7 := (K k 7 : ℤ))
    (K1_8 := (K k 8 : ℤ))
    (K1_9 := (K k 9 : ℤ))
    (K2_1 := (K l 1 : ℤ))
    (K2_10 := (K l 10 : ℤ))
    (K2_2 := (K l 2 : ℤ))
    (K2_3 := (K l 3 : ℤ))
    (K2_4 := (K l 4 : ℤ))
    (K2_5 := (K l 5 : ℤ))
    (K2_6 := (K l 6 : ℤ))
    (K2_7 := (K l 7 : ℤ))
    (K2_8 := (K l 8 : ℤ))
    (K2_9 := (K l 9 : ℤ))
    (L0 := (L0 : ℤ))
    (L1 := (L1 : ℤ))
    (L2 := (L2 : ℤ))
    (center0 := (Z n h : ℤ))
    (center1 := (Z n k : ℤ))
    (center2 := (Z n l : ℤ))
    (h0_0 := (h 0 : ℤ))
    (h0_1 := (h 1 : ℤ))
    (h0_2 := (h 2 : ℤ))
    (h0_3 := (h 3 : ℤ))
    (h0_4 := (h 4 : ℤ))
    (h0_5 := (h 5 : ℤ))
    (h0_6 := (h 6 : ℤ))
    (h0_7 := (h 7 : ℤ))
    (h0_8 := (h 8 : ℤ))
    (h0_9 := (h 9 : ℤ))
    (h1_0 := (k 0 : ℤ))
    (h1_1 := (k 1 : ℤ))
    (h1_2 := (k 2 : ℤ))
    (h1_3 := (k 3 : ℤ))
    (h1_4 := (k 4 : ℤ))
    (h1_5 := (k 5 : ℤ))
    (h1_6 := (k 6 : ℤ))
    (h1_7 := (k 7 : ℤ))
    (h1_8 := (k 8 : ℤ))
    (h1_9 := (k 9 : ℤ))
    (h2_0 := (l 0 : ℤ))
    (h2_1 := (l 1 : ℤ))
    (h2_2 := (l 2 : ℤ))
    (h2_3 := (l 3 : ℤ))
    (h2_4 := (l 4 : ℤ))
    (h2_5 := (l 5 : ℤ))
    (h2_6 := (l 6 : ℤ))
    (h2_7 := (l 7 : ℤ))
    (h2_8 := (l 8 : ℤ))
    (h2_9 := (l 9 : ℤ))
    (n := (n : ℤ))
    (c0000 := Int.natCast_nonneg n)
    (c0001 := Int.natCast_nonneg (h 0))
    (c0002 := Int.natCast_nonneg (h 1))
    (c0003 := Int.natCast_nonneg (h 2))
    (c0004 := Int.natCast_nonneg (h 3))
    (c0005 := Int.natCast_nonneg (h 4))
    (c0006 := Int.natCast_nonneg (h 5))
    (c0007 := Int.natCast_nonneg (h 6))
    (c0008 := Int.natCast_nonneg (h 7))
    (c0009 := Int.natCast_nonneg (h 8))
    (c0010 := Int.natCast_nonneg (h 9))
    (c0011 := w0int)
    (c0012 := by exact_mod_cast zh)
    (c0013 := Int.natCast_nonneg (k 0))
    (c0014 := Int.natCast_nonneg (k 1))
    (c0015 := Int.natCast_nonneg (k 2))
    (c0016 := Int.natCast_nonneg (k 3))
    (c0017 := Int.natCast_nonneg (k 4))
    (c0018 := Int.natCast_nonneg (k 5))
    (c0019 := Int.natCast_nonneg (k 6))
    (c0020 := Int.natCast_nonneg (k 7))
    (c0021 := Int.natCast_nonneg (k 8))
    (c0022 := Int.natCast_nonneg (k 9))
    (c0023 := w1int)
    (c0024 := by exact_mod_cast zk)
    (c0025 := Int.natCast_nonneg (l 0))
    (c0026 := Int.natCast_nonneg (l 1))
    (c0027 := Int.natCast_nonneg (l 2))
    (c0028 := Int.natCast_nonneg (l 3))
    (c0029 := Int.natCast_nonneg (l 4))
    (c0030 := Int.natCast_nonneg (l 5))
    (c0031 := Int.natCast_nonneg (l 6))
    (c0032 := Int.natCast_nonneg (l 7))
    (c0033 := Int.natCast_nonneg (l 8))
    (c0034 := Int.natCast_nonneg (l 9))
    (c0035 := w2int)
    (c0036 := by exact_mod_cast zl)
    (c0037 := p0.k1)
    (c0038 := p0.k2)
    (c0039 := p0.k3)
    (c0040 := p0.k4)
    (c0041 := p0.k5)
    (c0042 := p0.k6)
    (c0043 := p0.k7)
    (c0044 := p0.k8)
    (c0045 := p0.k9)
    (c0046 := p0.k10)
    (c0047 := p0.e0)
    (c0048 := p0.e1)
    (c0049 := p0.e2)
    (c0050 := p0.e3)
    (c0051 := p0.e4)
    (c0052 := p0.e5)
    (c0053 := p0.e6)
    (c0054 := p0.e7)
    (c0055 := p0.e8)
    (c0056 := p0.e9)
    (c0057 := p0.center)
    (c0058 := p0.lpos)
    (c0059 := p0.l_le_h)
    (c0060 := p0.hbound)
    (c0061 := p0.l_support)
    (c0062 := p0.h_support)
    (c0063 := p0.supp1)
    (c0064 := p0.supp2)
    (c0065 := p0.supp3)
    (c0066 := p0.supp4)
    (c0067 := p0.supp5)
    (c0068 := p0.supp6)
    (c0069 := p0.supp7)
    (c0070 := p0.supp8)
    (c0071 := p0.supp9)
    (c0072 := p0.out0)
    (c0073 := p0.out1)
    (c0074 := p0.out2)
    (c0075 := p0.out3)
    (c0076 := p0.out4)
    (c0077 := p0.out5)
    (c0078 := p0.out6)
    (c0079 := p0.out7)
    (c0080 := p0.out8)
    (c0081 := p0.out9)
    (c0082 := p1.k1)
    (c0083 := p1.k2)
    (c0084 := p1.k3)
    (c0085 := p1.k4)
    (c0086 := p1.k5)
    (c0087 := p1.k6)
    (c0088 := p1.k7)
    (c0089 := p1.k8)
    (c0090 := p1.k9)
    (c0091 := p1.k10)
    (c0092 := p1.e0)
    (c0093 := p1.e1)
    (c0094 := p1.e2)
    (c0095 := p1.e3)
    (c0096 := p1.e4)
    (c0097 := p1.e5)
    (c0098 := p1.e6)
    (c0099 := p1.e7)
    (c0100 := p1.e8)
    (c0101 := p1.e9)
    (c0102 := p1.center)
    (c0103 := p1.lpos)
    (c0104 := p1.l_le_h)
    (c0105 := p1.hbound)
    (c0106 := p1.l_support)
    (c0107 := p1.h_support)
    (c0108 := p1.supp1)
    (c0109 := p1.supp2)
    (c0110 := p1.supp3)
    (c0111 := p1.supp4)
    (c0112 := p1.supp5)
    (c0113 := p1.supp6)
    (c0114 := p1.supp7)
    (c0115 := p1.supp8)
    (c0116 := p1.supp9)
    (c0117 := p1.out0)
    (c0118 := p1.out1)
    (c0119 := p1.out2)
    (c0120 := p1.out3)
    (c0121 := p1.out4)
    (c0122 := p1.out5)
    (c0123 := p1.out6)
    (c0124 := p1.out7)
    (c0125 := p1.out8)
    (c0126 := p1.out9)
    (c0127 := p2.k1)
    (c0128 := p2.k2)
    (c0129 := p2.k3)
    (c0130 := p2.k4)
    (c0131 := p2.k5)
    (c0132 := p2.k6)
    (c0133 := p2.k7)
    (c0134 := p2.k8)
    (c0135 := p2.k9)
    (c0136 := p2.k10)
    (c0137 := p2.e0)
    (c0138 := p2.e1)
    (c0139 := p2.e2)
    (c0140 := p2.e3)
    (c0141 := p2.e4)
    (c0142 := p2.e5)
    (c0143 := p2.e6)
    (c0144 := p2.e7)
    (c0145 := p2.e8)
    (c0146 := p2.e9)
    (c0147 := p2.center)
    (c0148 := p2.lpos)
    (c0149 := p2.l_le_h)
    (c0150 := p2.hbound)
    (c0151 := p2.l_support)
    (c0152 := p2.h_support)
    (c0153 := p2.supp1)
    (c0154 := p2.supp2)
    (c0155 := p2.supp3)
    (c0156 := p2.supp4)
    (c0157 := p2.supp5)
    (c0158 := p2.supp6)
    (c0159 := p2.supp7)
    (c0160 := p2.supp8)
    (c0161 := p2.supp9)
    (c0162 := p2.out0)
    (c0163 := p2.out1)
    (c0164 := p2.out2)
    (c0165 := p2.out3)
    (c0166 := p2.out4)
    (c0167 := p2.out5)
    (c0168 := p2.out6)
    (c0169 := p2.out7)
    (c0170 := p2.out8)
    (c0171 := p2.out9)
    (c0172 := neInt)
    (c0173 := ubInt)
    (c0174 := by exact_mod_cast nh)
    (c0175 := by exact_mod_cast nk)
    (c0176 := by exact_mod_cast nl)
    (c0177 := nfInt)

end MathFleetW11.KaprekarCoverageApplication
/- End component: ClassifyEightApplication.inc.lean. -/


namespace MathFleetW11.KaprekarCoverageAssembled

theorem no_nine : OMA.R_oeis_a164735_R1_H2_R1_H1_R1.H1 := by
  intro n
  dsimp only
  intro h k l hw0 hw1 hw2 hz0 hz1 hz2 he0 he1 he2 hne hub
  change MathFleetW11.KaprekarThresholdAdapter.Edge n h k at he0
  change MathFleetW11.KaprekarThresholdAdapter.Edge n k l at he1
  change MathFleetW11.KaprekarThresholdAdapter.Edge n l h at he2
  exact MathFleetW11.KaprekarNoNineApplication.noNine_natural
    n h k l hw0 hw1 hw2 hz0 hz1 hz2 he0 he1 he2 hne hub

theorem classify_eight : OMA.R_oeis_a164735_R1_H2_R1_H1_R1.H2 := by
  intro n
  dsimp only
  intro h k l hw0 hw1 hw2 hz0 hz1 hz2 he0 he1 he2 hne hub hn0 hn1 hn2
  change MathFleetW11.KaprekarThresholdAdapter.Edge n h k at he0
  change MathFleetW11.KaprekarThresholdAdapter.Edge n k l at he1
  change MathFleetW11.KaprekarThresholdAdapter.Edge n l h at he2
  exact MathFleetW11.KaprekarCoverageApplication.classify_of_raw
    MathFleetW11.KaprekarCoverageResearch.classifyEight_arithmetic_exclusion
    n h k l hw0 hw1 hw2 hz0 hz1 hz2 he0 he1 he2 hne hub hn0 hn1 hn2

end MathFleetW11.KaprekarCoverageAssembled

theorem OMA.solution : OMA.R_oeis_a164735_R1_H2_R1.H1 :=
  OMA.R_oeis_a164735_R1_H2_R1_H1_R1.main
    MathFleetW11.KaprekarCoverageAssembled.no_nine
    MathFleetW11.KaprekarCoverageAssembled.classify_eight
