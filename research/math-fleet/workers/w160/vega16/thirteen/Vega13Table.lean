import Vega13Fold

/-! The checked positive graph maps in the residual 16-to-13 support census. -/
namespace W160Vega13Fold.Table
open W160VegaRounding

def covers (e : ℕ) (x : V) : Bool := e.testBit (originalSlot x)

def vertex (e : ℕ) (x : V) : T :=
  let c := (e >>> (16 + 4 * originalSlot x)) % 16
  if h : c < 5 then .inl ⟨c, h⟩ else .inr ⟨(c-5) % 8, Nat.mod_lt _ (by decide)⟩

def Valid (e : ℕ) : Prop := ∀ x y : V, covers e x = true → covers e y = true →
  adj x y → rel (vertex e x) (vertex e y)

instance (e : ℕ) : Decidable (Valid e) := by unfold Valid; infer_instance

def rows0 : List ℕ := [961767652050144753418237, 961767652050136164532207, 961767652045746706907071, 961767651979780305256319, 890617332062590131568634, 960550329034659381510131, 960550329034384503603159, 866997426382959890659067]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sound0 : rows0.all (fun e => decide (Valid e)) = true := by decide +kernel

def rows1 : List ℕ := [866997426382891171182303, 955698790307208776183294, 955698790307208776248823, 954093302041958849502203, 954093302111223265942519, 890029629219439672295421, 550178924831453137207035, 309168989120996235083487]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sound1 : rows1.all (fun e => decide (Valid e)) = true := by decide +kernel

def rows2 : List ℕ := [96833446968572321529342, 335953834299946524081655, 549002801363062235397115, 549018951138103426022391, 335989578659059103561723, 96938383703787884115935, 309913953432462164029438, 550162775352844270039031]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sound2 : rows2.all (fun e => decide (Valid e)) = true := by decide +kernel

def rows3 : List ℕ := [335401301605779571269627, 335437046261324474212343]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sound3 : rows3.all (fun e => decide (Valid e)) = true := by decide +kernel

def rows : List ℕ := rows0 ++ rows1 ++ rows2 ++ rows3
theorem sound : rows.all (fun e => decide (Valid e)) = true := by
  simp [rows, sound0, sound1, sound2, sound3]

theorem good (e : ℕ) (w : V → ℝ) (hr : e ∈ rows)
    (hc : ∀ x, 0 < w x → covers e x = true) : GoodOn (vertex e) w := by
  have h : Valid e := of_decide_eq_true (List.all_eq_true.mp sound e hr)
  intro x y hxy hx hy
  exact h x y (hc x hx) (hc y hy) hxy

end W160Vega13Fold.Table
