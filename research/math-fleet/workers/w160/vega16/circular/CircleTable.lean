import CircleFold

/-! The eight maximal supports beyond the Wagner table with homomorphisms into the eleven-vertex Andrasfai graph. -/
namespace W160CircleFold.Table
open W160VegaRounding

def slot : V → ℕ
  | .inl p => p.val
  | .inr t => 8+t.val

def covered (e : ℕ) (x : V) : Bool := e.testBit (slot x)
def image (e : ℕ) (x : V) : W160Andrasfai.V :=
  ⟨((e >>> (16+4*slot x)) % 16) % 11, Nat.mod_lt _ (by decide)⟩

def Valid (e : ℕ) : Prop := ∀ x y : V, covered e x = true → covered e y = true →
  adj x y → W160CircleFold.rel (image e x) (image e y)
instance (e : ℕ) : Decidable (Valid e) := by unfold Valid; infer_instance

def rows : List ℕ := [35127213266875660827135, 35177958999974611317759, 302360906540749427302143, 528909010395061573832703, 529975247605937074124799, 302259415406794512637951, 34245488827676230713087, 35189488215020679756799]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound : rows.all (fun e => decide (Valid e)) = true := by decide +kernel

theorem sparse_mask_of_table_entry (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : (∑ x, w x) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (e : ℕ) (he : e ∈ rows) (hc : ∀ x, 0 < w x → covered e x = true) :
    ∃ (K : Finset V) (j : V), j ∉ K ∧ (∑ x ∈ K, w x) ≤ 1/2 ∧
      1/2 - (∑ x ∈ K, w x) ≤ w j ∧ 25 * energy (choose w K j) ≤ 1 := by
  have hvalid : Valid e := of_decide_eq_true (List.all_eq_true.mp sound e he)
  apply sparse_mask_of_circle_fold (image e) w hw hm hind
  intro x y hxy hx hy
  exact hvalid x y (hc x hx) (hc y hy) hxy

end W160CircleFold.Table
