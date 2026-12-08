import Init
notation "ℕ" => Nat
namespace W160VegaRounding

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance

end W160VegaRounding
namespace W160TenPacket
def neighbors : Array ℕ := #[896, 832, 672, 592, 392, 324, 170, 85, 51, 15]
end W160TenPacket
namespace W160TenMeaning
open W160TenPacket
abbrev V := Fin 10
def rel (x y : V) : Prop := (neighbors[x.val]!).testBit y.val = true
instance (x y : V) : Decidable (rel x y) := inferInstanceAs (Decidable ((neighbors[x.val]!).testBit y.val = true))
end W160TenMeaning
namespace W160TenTables
open W160VegaRounding
abbrev X := Fin 10
private instance (p : V → Prop) [∀ v, Decidable (p v)] : Decidable (∀ v, p v) :=
  decidable_of_iff ((∀ i : Fin 8, p (.inl i)) ∧ (∀ i : Fin 8, p (.inr i))) (by
    constructor
    · intro h v
      cases v with
      | inl i => exact h.1 i
      | inr i => exact h.2 i
    · intro h
      exact ⟨fun i => h (.inl i), fun i => h (.inr i)⟩)
private def labels : V → ℕ
  | .inl i => i.val
  | .inr i => 8+i.val

private def masks : Array ℕ := #[65277, 65263, 65215, 65151, 65021, 65007, 64959, 64895, 63485, 63471, 63423, 63359, 61437, 61423, 61375, 61311, 65267, 65239, 65018, 65011, 64508, 64506, 64494, 64477, 64471, 64463, 64415, 64382, 63475, 63447, 61434, 61427, 57340, 57338, 57326, 57309, 57303, 57295, 57247, 57214, 49145, 49127, 49083, 49015, 32761, 32743, 32699, 32631, 49116, 49102, 32732, 32718, 16380, 16371, 16366, 16349, 16335, 16287, 16254]
private def images : Array ℕ := #[2834576781538825222, 3911202074781549911, 3911202074647332215, 3911202072634197335, 7140021843535417346, 8216647136777879827, 8216647136643924275, 8216647134630789395, 8217104937338868742, 7140743591309083991, 7140743591174866295, 7140743589161731415, 3909284350414639106, 2832923004384592147, 2832923004250636595, 2832923002237501715, 2850908650422665280, 3932037474280802129, 7166943362515562624, 8243567560826814600, 2843548795278669824, 2843548795815407744, 2843548795278473344, 2841930065053778689, 2841930065087300369, 2841930065053254449, 2841930064986669841, 2843548794204797056, 8243004618968662080, 7166362897181312849, 3931720957170118784, 2850873603984195720, 8217107126629382144, 8217107127166120064, 8217107126629185664, 8216086384701113089, 8216086384734634769, 8216086384700588849, 8216086384634004241, 8217107125555509376, 1189112364775469058, 1190467147778754423, 1189112364708360226, 1190467146705143671, 87354039606931458, 88110834313594743, 87354039539822626, 88110833239983991, 32248145178350336, 32793563074934096, 6833642571911936, 7080066320184656, 11598221877970432, 41192391410384998, 20356991634376288, 19019732091297793, 19019732090904577, 19019731973857297, 11598219998987872]

def active (k : Fin 59) (v : V) : Bool := (masks[k.val]!).testBit (labels v)

def image (k : Fin 59) (v : V) : X :=
  ⟨((images[k.val]! >>> (4*labels v)) % 16) % 10, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem preserves_edges : ∀ (k : Fin 59) (i j : V),
    active k i = true → active k j = true → adj i j →
    W160TenMeaning.rel (image k i) (image k j) := by decide +kernel

#print axioms preserves_edges
end W160TenTables
