module
public import Std
public section

namespace Erdos132.SingleEdgeProfiles

/-- The first upper-triangular edge occupies the two least significant bits. -/
@[expose] def colour (s w i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  (w / 4^(a*(2*s-a-1)/2 + (b-a-1))) % 4

@[expose] def mass (s w : Nat) (c : Fin 4) : Nat :=
  ((List.range s).map fun i => ((List.range s).filter fun j =>
    decide (i < j) && (colour s w i j == c.val)).length).sum

@[expose] def degree (s w x : Nat) (c : Fin 4) : Nat :=
  ((List.range s).filter fun y => (x != y) && (colour s w x y == c.val)).length

@[expose] def common (s w x : Nat) (c : Fin 4) : Nat := mass s w c - degree s w x c

@[expose] def word8 (i : Fin 14) : Nat := #[68196531255382016,48019775983990288,2463906216655440,8518778808197264,37444339273656660,52607892106864980,28638411761925780,7451625716629140,48301300699438116,1887842234464548,72034771448999716,72000956521678756,72001441852379044,24000777093222116][i.val]!
@[expose] def word9 (i : Fin 4) : Nat := #[3147022743509375416464,696431585994286357392,2268414264231282321924,4718767191127854824292][i.val]!

/-- Maximum degree at an omitted vertex for a fixed colour frequency on its complement. -/
@[expose] def cap8 (h : Nat) : Nat := #[7,2,3,3,2,2,5,5,6,4,4,3,2][h]?.getD 0
@[expose] def cap9 (h : Nat) : Nat := #[0,0,2,3,2,2,1,2,0,0,6,5,4,3,4][h]?.getD 0

@[expose] def Could (s w x : Nat) (cap : Nat → Nat) (low : Fin 4) : Prop :=
  ∀ c : Fin 4, c ≠ low → s+1 < mass s w c + cap (common s w x c)

instance (s w x : Nat) (cap : Nat → Nat) (low : Fin 4) : Decidable (Could s w x cap low) := by
  unfold Could
  infer_instance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem bound8 : ∀ (i : Fin 14) (x : Fin 8) (c : Fin 4),
    degree 8 (word8 i) x c ≤ cap8 (common 8 (word8 i) x c) := by decide +kernel

theorem bound9 : ∀ (i : Fin 4) (x : Fin 9) (c : Fin 4),
    degree 9 (word9 i) x c ≤ cap9 (common 9 (word9 i) x c) := by decide +kernel

theorem candidates8 : ∀ (i : Fin 14) (x : Fin 8) (l : Fin 4),
    Could 8 (word8 i) x cap8 l → (i = 6 ∧ x = 1) ∨ i = 7 := by decide +kernel

theorem candidates9 : ∀ (i : Fin 4) (x : Fin 9) (l : Fin 4),
    Could 9 (word9 i) x cap9 l → i = 1 := by decide +kernel

theorem exceptional_mass : ∀ c, mass 8 (word8 6) c = 7 := by decide +kernel

theorem atMostOneLarge : ∀ (i : Fin 14) (x : Fin 8),
    ((i=6 ∧ x=1) ∨ i=7) → ∀ c d : Fin 4, 2 < degree 8 (word8 i) x c →
    2 < degree 8 (word8 i) x d → c=d := by decide +kernel

theorem regular8 : ∀ (x : Fin 8) (c : Fin 4),
    degree 8 (word8 7) x c = if c=0 then 1 else 2 := by decide +kernel

theorem common8 : ∀ (x : Fin 8) (c : Fin 4),
    common 8 (word8 7) x c = if c=0 then 3 else 6 := by decide +kernel

theorem regular9 : ∀ (x : Fin 9) (c : Fin 4), degree 9 (word9 1) x c = 2 := by decide +kernel

theorem mass9 : ∀ c, mass 9 (word9 1) c = 9 := by decide +kernel

private theorem two_other : ∀ l : Fin 4, ∃ a b : Fin 4, a≠l ∧ b≠l ∧ a≠b := by decide

/-- Given two compatible eight-site deletion charts, three popular unmarked colours
force the unique colour-regular retained template on the left. -/
theorem forced8 (i j : Fin 14) (x y : Fin 8) (l r : Fin 4)
    (p : Fin 4 → Fin 4) (inj : ∀ {a b}, p a = p b → a=b)
    (shared : ∀ c, common 8 (word8 i) x c = common 8 (word8 j) y (p c))
    (heavy : ∀ c, c≠l → 9 < mass 8 (word8 i) c + degree 8 (word8 j) y (p c))
    (right : Could 8 (word8 j) y cap8 r) : i=7 := by
  have left : Could 8 (word8 i) x cap8 l := by
    intro c ne
    have bounded := bound8 j y (p c)
    rw [←shared c] at bounded
    have h := heavy c ne
    omega
  rcases candidates8 i x l left with ⟨rfl,rfl⟩ | good
  · obtain ⟨a,b,al,bl,ab⟩ := two_other l
    have ha := heavy a al
    have hb := heavy b bl
    rw [exceptional_mass] at ha hb
    have eq := atMostOneLarge j y (candidates8 j y r right) (p a) (p b) (by omega) (by omega)
    exact (ab (inj eq)).elim
  · exact good

/-- Both compatible copies of the regular template give the same degree
coordinatewise at *every* common vertex, including the distinguished colour. -/
theorem equal_degrees8 (x y : Fin 8) (p : Fin 4 → Fin 4) (inj : ∀ {a b}, p a = p b → a=b)
    (shared : ∀ c, common 8 (word8 7) x c = common 8 (word8 7) y (p c))
    (u v : Fin 8) (c : Fin 4) : degree 8 (word8 7) u c = degree 8 (word8 7) v (p c) := by
  have e := shared 0
  simp only [common8] at e
  have zero : p 0=0 := by
    by_cases nz : p 0=0
    · exact nz
    · simp [nz] at e
  rw [regular8, regular8]
  by_cases hc : c=0
  · simp [hc, zero]
  · have pc : p c≠0 := fun h => hc (inj (h.trans zero.symm))
    simp [hc,pc]

/-- Twin sites in the eight-site model force a pair of circles with three common sites. -/
theorem twin_collision8 : ∀ a : Fin 8, ∃ s i j : Fin 8,
    a≠s ∧ a≠i ∧ a≠j ∧ s≠i ∧ s≠j ∧ i≠j ∧
    colour 8 (word8 7) i s = colour 8 (word8 7) i a ∧
    colour 8 (word8 7) j s = colour 8 (word8 7) j a := by decide +kernel

/-- On ten sites all surviving unmarked colours have multiplicity eleven. -/
theorem forced9 (i j : Fin 4) (x y : Fin 9) (l r : Fin 4)
    (p : Fin 4 → Fin 4)
    (shared : ∀ c, common 9 (word9 i) x c = common 9 (word9 j) y (p c))
    (heavy : ∀ c, c≠l → 10 < mass 9 (word9 i) c + degree 9 (word9 j) y (p c))
    (right : Could 9 (word9 j) y cap9 r) :
    ∀ c, mass 9 (word9 i) c + degree 9 (word9 j) y (p c) = 11 := by
  have left : Could 9 (word9 i) x cap9 l := by
    intro c ne
    have bounded := bound9 j y (p c)
    rw [←shared c] at bounded
    have h := heavy c ne
    omega
  have hi := candidates9 i x l left
  have hj := candidates9 j y r right
  subst i; subst j
  intro c
  rw [mass9, regular9]

end Erdos132.SingleEdgeProfiles
#print axioms Erdos132.SingleEdgeProfiles.forced8
#print axioms Erdos132.SingleEdgeProfiles.equal_degrees8
#print axioms Erdos132.SingleEdgeProfiles.twin_collision8
#print axioms Erdos132.SingleEdgeProfiles.forced9
