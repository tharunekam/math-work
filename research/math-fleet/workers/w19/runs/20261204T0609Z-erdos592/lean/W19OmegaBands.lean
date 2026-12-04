/- SPDX-License-Identifier: Apache-2.0
At the single limit root, reserve a disjoint range of ladder indices before
the first leaf of each physical row. All possible splitting heights and the
outer root index are separated from physical leaves of every row.
-/
import W19OmegaSplitLevels
import W19OmegaSparse
namespace W19OmegaBands
open W19OmegaRows W19OmegaTrace W19OmegaLadder W19OmegaSplitLevels W19OmegaSparse Erdos591Proof Set
noncomputable section

def start : ℕ → ℕ
  | 0 => 0
  | j+1 => start j+j+4

def finish (j : ℕ) := start j+j+3

theorem start_mono : StrictMono start := strictMono_nat_of_lt_succ (fun j => by
  change start j < start j+j+4
  omega)

theorem prior_slot {i j : ℕ} (h : i<j) : finish i<start j := by
  apply lt_of_lt_of_le _ (start_mono.monotone (Nat.succ_le_of_lt h))
  change start i+i+3 < start i+i+4
  omega

theorem finish_mono : StrictMono finish := by
  intro i j h
  exact (prior_slot h).trans_le (by change start j≤start j+j+3; omega)

abbrev slot (n : ℕ) := Nat.pair n 0
def top (f : ℕ → ℕ) (n : ℕ) := f (start (slot n)+n+2)
def move (f : ℕ → ℕ) (n r : ℕ) := f (start (slot n)+r)
def leafCode (f : ℕ → ℕ) (j : ℕ) := f (finish j)

theorem move_mono {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) : StrictMono (move f n) :=
  fun _ _ h => hf (Nat.add_lt_add_left h _)

theorem top_first {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) :
    top f n<leafCode f (slot n) := by
  apply hf
  have hn : n≤slot n := Nat.left_le_pair n 0
  change start (slot n)+n+2<start (slot n)+slot n+3
  omega

theorem top_mono {f : ℕ → ℕ} (hf : StrictMono f) : StrictMono (top f) := by
  intro i j h
  have sep : finish (slot i)<start (slot j) := prior_slot (Nat.pair_lt_pair_left 0 h)
  apply (top_first hf i).trans
  apply hf
  exact sep.trans_le (by omega)

theorem leaf_outside {f : ℕ → ℕ} (hf : StrictMono f) (n j : ℕ) :
    leafCode f j < f (start (slot n)) ∨ top f n < leafCode f j := by
  by_cases h : j<slot n
  · exact Or.inl (hf (prior_slot h))
  · exact Or.inr ((top_first hf n).trans_le ((hf.comp finish_mono).monotone (le_of_not_gt h)))

private theorem exists_padding (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) :
    ∃ p : Lift (n+1) (top f n), p.Moves (move f n) := by
  apply exists_lift _ (move_mono hf n)
  exact hf.monotone (by change start (slot n)+(n+1)≤start (slot n)+n+2; omega)

def padding (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) : Lift (n+1) (top f n) :=
  (exists_padding f hf n).choose

theorem padding_moves (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) :
    (padding f hf n).Moves (move f n) := (exists_padding f hf n).choose_spec

def result (f : ℕ → ℕ) (hf : StrictMono f) (n : ℕ) (x : Nest ℕ n) : Nest ℕ (top f n) :=
  (padding f hf n).realize (sparseRow (leafCode f) n x)

def bandCopy (f : ℕ → ℕ) (hf : StrictMono f) (x : Carrier) : Carrier :=
  row (top f (height x)) (result f hf _ (ofLex x).2)

theorem bandCopy_mono (f : ℕ → ℕ) (hf : StrictMono f) : StrictMono (bandCopy f hf) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  cases h with
  | left _ _ h => exact Sigma.Lex.left _ _ (top_mono hf h)
  | right _ _ h => exact Sigma.Lex.right _ _ ((padding f hf _).mono
      (sparseRow_mono _ (hf.comp finish_mono) _ h))

theorem branching_band {f : ℕ → ℕ} (hf : StrictMono f) {n r : ℕ} {x : Nest ℕ n}
    (h : Branching (top f n) (result f hf n x) r) :
    r∈range f ∧ f (start (slot n))<r ∧ r<top f n := by
  obtain ⟨q,hq,rfl⟩ := branching_image _ _ (padding_moves f hf n) _ _ h
  obtain ⟨hl,hu⟩ := level_bounds hq
  refine ⟨⟨_,rfl⟩,hf (by change start (slot n)<start (slot n)+q; omega),hf ?_⟩
  change start (slot n)+q<start (slot n)+n+2
  omega

/-- Every index that could enter the limit-root label belongs to the range
of f; the cap exceeds all genuine physical branch heights. -/
abbrev RootIndex (x : Carrier) (k : ℕ) := k=height x ∨ Branching (height x) (ofLex x).2 k

theorem root_index_band {f : ℕ → ℕ} (hf : StrictMono f) (x : Carrier) (r : ℕ)
    (h : RootIndex (bandCopy f hf x) r) :
    r∈range f ∧ f (start (slot (height x)))≤r ∧ r≤top f (height x) := by
  rcases h with rfl|hb
  · exact ⟨⟨_,rfl⟩,hf.monotone (by change start _≤start _+_+2; omega),le_rfl⟩
  · have b := branching_band hf hb
    exact ⟨b.1,b.2.1.le,b.2.2.le⟩

theorem row_trace {f : ℕ → ℕ} (hf : StrictMono f) (x : Carrier) :
    ∃ t, sequence (bandCopy f hf x) = leafCode f (slot (height x)) :: t ∧
      (sequence (bandCopy f hf x)).Pairwise (· < ·) ∧
      ∀ y∈sequence (bandCopy f hf x), ∃ k, y=leafCode f (Nat.pair (height x) k) := by
  rcases x with ⟨n,x⟩
  have eq : sequence (bandCopy f hf (row n x)) =
      leaves (n+1) (sparseRow (leafCode f) n x) := same_leaves _ _
  obtain ⟨t,ht,hs,hin⟩ := sparseRow_support (leafCode f) (hf.comp finish_mono) n x
  refine ⟨t,eq.trans ht,?_,?_⟩
  · change (sequence (bandCopy f hf (row n x))).Pairwise (· < ·)
    rw [eq,ht]
    exact hs
  · intro y hy
    change y∈sequence (bandCopy f hf (row n x)) at hy
    exact hin y ((eq.trans ht) ▸ hy)

theorem below_first_below_root {f : ℕ → ℕ} (hf : StrictMono f) (x y : Carrier) {a r : ℕ}
    (ha : a∈sequence (bandCopy f hf x)) (lt : a<leafCode f (slot (height y)))
    (hr : RootIndex (bandCopy f hf y) r) : a<r := by
  obtain ⟨_,_,_,H⟩ := row_trace hf x
  obtain ⟨k,rfl⟩ := H a ha
  rcases leaf_outside hf (height y) (Nat.pair (height x) k) with h|h
  · exact h.trans_le (root_index_band hf y r hr).2.1
  · have earlier : Nat.pair (height x) k < slot (height y) :=
      (hf.comp finish_mono).lt_iff_lt.mp lt
    exact (not_lt_of_ge ((hf (prior_slot earlier)).le.trans
      (root_index_band hf y _ (Or.inl rfl)).2.1) h).elim

theorem root_ne_leaf {f : ℕ → ℕ} (hf : StrictMono f) (x y : Carrier) {a : ℕ}
    (ha : a∈sequence (bandCopy f hf x)) : ¬ RootIndex (bandCopy f hf y) a := by
  intro hr
  obtain ⟨_,_,_,H⟩ := row_trace hf x
  obtain ⟨k,rfl⟩ := H a ha
  have band := (root_index_band hf y _ hr).2
  exact (leaf_outside hf (height y) _).elim (not_lt_of_ge band.1) (not_lt_of_ge band.2)

end
end W19OmegaBands
