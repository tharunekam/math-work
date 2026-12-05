import NineFold

/-! The 46 maximal supports with homomorphisms into the nine-vertex graph. -/
namespace W160NineFold.Table
open W160VegaRounding

def slot : V → ℕ
  | .inl p => p.val
  | .inr t => 8+t.val

def covered (e : ℕ) (x : V) : Bool := e.testBit (slot x)
def image (e : ℕ) (x : V) : W160NineMeaning.V :=
  ⟨((e >>> (16+4*slot x)) % 16) % 9, Nat.mod_lt _ (by decide)⟩

def Valid (e : ℕ) : Prop := ∀ x y : V, covered e x = true → covered e y = true →
  adj x y → W160NineMeaning.rel (image e x) (image e y)
instance (e : ℕ) : Decidable (Valid e) := by unfold Valid; infer_instance

def rows_0 : List ℕ := [114877130356648724070119, 39596039742798651653751, 609336671377879508254201, 604908371912093958733243, 382957892887301266668285, 312417548069463756700411, 312417548034275173530351, 312417548027678106909375]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound_0 : rows_0.all (fun e => decide (Valid e)) = true := by decide +kernel

def rows_1 : List ℕ := [383545882728070077020799, 609314779661694184650727, 604887628531362872620919, 114820642550819198398457, 39557998482018600808379, 312569713388501600365565, 312569713391798524636151, 312274570005587517631471]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound_1 : rows_1.all (fun e => decide (Valid e)) = true := by decide +kernel

def rows_2 : List ℕ := [383404053183356880350143, 312569713300549261126527, 170051528480634093755901, 170051528483931018026487, 170069903185779408100847, 99197584188955565284799, 170051528392681754516863, 99280485666500184168445]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound_2 : rows_2.all (fun e => decide (Valid e)) = true := by decide +kernel

def rows_3 : List ℕ := [170134501727640797894651, 170134501692452214724591, 170134501685855148103615, 99280629092157624997759, 115706072680672465583068, 115759115232632438324174, 30695743010976810726906, 30695743010974663505395]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound_3 : rows_3.all (fun e => decide (Valid e)) = true := by decide +kernel

def rows_4 : List ℕ := [172422221840687346808286, 30732635968663694341591, 454825804206548195536634, 454825804206546048315123, 313745119037828402048734, 454823507403227654516439, 609281547243554584190940, 609314994915010844614606]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound_4 : rows_4.all (fun e => decide (Valid e)) = true := by decide +kernel

def rows_5 : List ℕ := [1224769456448481542137, 1589045926471991312359, 1224769453149946658747, 1589045873695433178999, 394463404034235580380, 672249651162213531598]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sound_5 : rows_5.all (fun e => decide (Valid e)) = true := by decide +kernel

def group (k : Fin 6) : List ℕ := ![rows_0, rows_1, rows_2, rows_3, rows_4, rows_5] k

theorem sound (k : Fin 6) : (group k).all (fun e => decide (Valid e)) = true := by
  fin_cases k <;> first | exact sound_0 | exact sound_1 | exact sound_2 | exact sound_3 | exact sound_4 | exact sound_5

theorem sparse_mask_of_table_entry (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : (∑ x, w x) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (k : Fin 6) (e : ℕ) (he : e ∈ group k) (hc : ∀ x, 0 < w x → covered e x = true) :
    ∃ (K : Finset V) (j : V), j ∉ K ∧ (∑ x ∈ K, w x) ≤ 1/2 ∧
      1/2 - (∑ x ∈ K, w x) ≤ w j ∧ 25 * energy (choose w K j) ≤ 1 := by
  have hvalid : Valid e := of_decide_eq_true (List.all_eq_true.mp (sound k) e he)
  apply sparse_mask_of_nine_fold (image e) w hw hm hind
  intro x y hxy hx hy
  exact hvalid x y (hc x hx) (hc y hy) hxy

end W160NineFold.Table
