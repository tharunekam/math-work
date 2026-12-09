import BandRemoval

/-! Aggregation of finitely many disjoint good cells and their excluded subcells. -/

open Filter
open scoped Topology BigOperators

namespace A071324.Density

def finiteUnion {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) (n : ℕ) : Prop :=
  ∃ i ∈ s, P i n

def DisjointOnPos {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n, 0 < n → P i n → P j n → False

theorem freq_congr_positive {P Q : ℕ → Prop} (h : ∀ n, 0 < n → (P n ↔ Q n)) (N : ℕ) :
    freq P N = freq Q N := le_antisymm
  (freq_mono_positive (fun n hn => (h n hn).mp) N)
  (freq_mono_positive (fun n hn => (h n hn).mpr) N)

theorem freq_or_eq_add {P Q : ℕ → Prop} (h : ∀ n, 0 < n → P n → Q n → False) (N : ℕ) :
    freq (fun n => P n ∨ Q n) N = freq P N + freq Q N := by
  apply le_antisymm
  · exact freq_cover _ _ _ N (fun _ _ hPQ => hPQ)
  · exact freq_add_disjoint_le (fun _ _ => Or.inl) (fun _ _ => Or.inr) h N

theorem freq_finiteUnion {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (hdis : DisjointOnPos s P) (N : ℕ) :
    freq (finiteUnion s P) N = ∑ i ∈ s, freq (P i) N := by
  classical
  revert hdis
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    apply freq_eq_zero_of_none
    rintro n _ ⟨i, hi, _⟩
    exact Finset.notMem_empty i hi
  | @insert a s ha ih =>
    intro hd
    have hin (j : ι) (hj : j ∈ s) : j ∈ insert a s := Finset.mem_insert_of_mem hj
    have hs : DisjointOnPos s P :=
      fun i hi j hj hij n hn hI hJ => hd i (hin i hi) j (hin j hj) hij n hn hI hJ
    have hd' : ∀ n, 0 < n → P a n → finiteUnion s P n → False := by
      rintro n hn hA ⟨j, hj, hJ⟩
      have haj : a ≠ j := by rintro rfl; exact ha hj
      exact hd a (Finset.mem_insert_self _ _) j (hin j hj) haj n hn hA hJ
    have heq : freq (finiteUnion (insert a s) P) N =
        freq (fun n => P a n ∨ finiteUnion s P n) N := by
      apply freq_congr_positive
      intro n _
      constructor
      · rintro ⟨j, hj, hJ⟩
        rcases Finset.mem_insert.mp hj with he | hm
        · exact Or.inl (he ▸ hJ)
        · exact Or.inr ⟨j, hm, hJ⟩
      · rintro (hA | ⟨j, hj, hJ⟩)
        · exact ⟨a, Finset.mem_insert_self _ _, hA⟩
        · exact ⟨j, hin j hj, hJ⟩
    rw [heq, freq_or_eq_add hd', ih hs, Finset.sum_insert ha]

theorem tendsto_freq_finiteUnion {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (d : ι → ℝ) (hdis : DisjointOnPos s P)
    (hd : ∀ i ∈ s, Tendsto (freq (P i)) atTop (𝓝 (d i))) :
    Tendsto (freq (finiteUnion s P)) atTop (𝓝 (∑ i ∈ s, d i)) := by
  classical
  have hsum : Tendsto (fun N => ∑ i ∈ s, freq (P i) N) atTop (𝓝 (∑ i ∈ s, d i)) := by
    exact tendsto_finset_sum s hd
  apply hsum.congr'
  exact .of_forall (fun N => (freq_finiteUnion s P hdis N).symm)

/-- A pointwise covering by the good cells and a bounded exceptional set controls the
total good density. This takes an eventual bound on the exceptional frequency and does
not require that its natural density exist. -/
theorem sum_cell_density_ge_of_bad_bound {ι : Type*} (s : Finset ι)
    (G : ι → ℕ → Prop) (g : ι → ℝ) (B Bad : ℕ → Prop) (d b : ℝ)
    (hdis : DisjointOnPos s G) (hg : ∀ j ∈ s, Tendsto (freq (G j)) atTop (𝓝 (g j)))
    (hd : Tendsto (freq B) atTop (𝓝 d)) (hbad : ∀ᶠ N in atTop, freq Bad N ≤ b)
    (hcover : ∀ n, 0 < n → B n → finiteUnion s G n ∨ Bad n) :
    d - b ≤ ∑ j ∈ s, g j := by
  have hlim : Tendsto (fun N => freq B N - freq (finiteUnion s G) N) atTop
      (𝓝 (d - ∑ j ∈ s, g j)) := hd.sub (tendsto_freq_finiteUnion s G g hdis hg)
  have hle : d - ∑ j ∈ s, g j ≤ b := by
    apply le_of_tendsto hlim
    filter_upwards [hbad] with N hN
    have h := freq_cover B (finiteUnion s G) Bad N hcover
    linarith
  linarith

/-- A family of exact local CRT density calculations can be assembled without a
probability space. Cell indices are the small-prime parts S in the intended application. -/
theorem bandExclusion_of_finite_cells
    (f : ℕ → ℝ) (B : ℝ → ℕ → ℕ → Prop) (d : ℝ → ℕ → ℝ)
    (hcells : ∀ t ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ i : ℕ, ε ≤ d t i →
      ∃ (s : Finset ℕ) (G E : ℕ → ℕ → Prop) (g e : ℕ → ℝ) (δ : ℝ),
        0 < δ ∧ ε / 2 ≤ (∑ j ∈ s, g j) ∧ DisjointOnPos s G ∧
        (∀ j ∈ s, Tendsto (freq (G j)) atTop (𝓝 (g j))) ∧
        (∀ j ∈ s, Tendsto (freq (E j)) atTop (𝓝 (e j))) ∧
        (∀ j ∈ s, κ * g j ≤ e j) ∧
        (∀ j ∈ s, ∀ n, 0 < n → G j n → B t i n) ∧
        (∀ j ∈ s, ∀ n, 0 < n → E j n → G j n ∧ δ ≤ |f n - t|)) :
    BandExclusion f B d := by
  intro t ε hε
  obtain ⟨κ, hκ, hrow⟩ := hcells t ε hε
  refine ⟨κ * (ε / 2), by positivity, ?_⟩
  intro i hi
  obtain ⟨s, G, E, g, e, δ, hδ, hmass, hdis, _hg, he, hfrac, hG, hE⟩ :=
    hrow i hi
  have hdisE : DisjointOnPos s E := by
    intro u hu v hv huv n hn hU hV
    exact hdis u hu v hv huv n hn (hE u hu n hn hU).1 (hE v hv n hn hV).1
  refine ⟨finiteUnion s E, ∑ j ∈ s, e j, δ, ?_, hδ,
    tendsto_freq_finiteUnion s E e hdisE he, ?_⟩
  · calc
      κ * (ε / 2) ≤ κ * (∑ j ∈ s, g j) := mul_le_mul_of_nonneg_left hmass hκ.le
      _ = ∑ j ∈ s, κ * g j := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ s, e j := Finset.sum_le_sum hfrac
  · rintro n hn ⟨j, hj, hJ⟩
    obtain ⟨hGood, hsep⟩ := hE j hj n hn hJ
    exact ⟨hG j hj n hn hGood, hsep⟩

end A071324.Density
