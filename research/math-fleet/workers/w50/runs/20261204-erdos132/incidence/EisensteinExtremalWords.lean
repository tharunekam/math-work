import EisensteinTriangleFamily

namespace Erdos132.EisensteinExtremalWords

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily

def plus (p q : Site) : Site := (p.1+q.1,p.2+q.2)
def minus (p q : Site) : Site := (p.1-q.1,p.2-q.2)
def step (p : Site) : Site := (p.1+p.2,2*p.2-p.1)
def stretch : Nat → Site → Site
  | 0, z => z
  | n+1, z => stretch n (step z)
def size (p : Site) := normSq p (0,0)
def vector (o : Site) (k : Nat) (p q : Site) := plus o (stretch k (minus p q))
def energy (o : Site) (k : Nat) (p q : Site) := size (vector o k p q)
def bitStep (b c : Bool) : Site := (binary b-binary c,0)

private theorem step_plus (p q : Site) : step (plus p q)=plus (step p) (step q) := by
  apply Prod.ext <;> dsimp [step,plus] <;> omega

theorem stretch_plus (k : Nat) (p q : Site) :
    stretch k (plus p q)=plus (stretch k p) (stretch k q) := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih => simp only [stretch,step_plus,ih]

theorem stretch_injective (k : Nat) : ∀ {p q : Site}, stretch k p=stretch k q → p=q := by
  induction k with
  | zero => intro p q h; exact h
  | succ k ih =>
    intro p q h
    have eq := ih h
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    apply Prod.ext <;> dsimp [step] at hx hy ⊢ <;> omega

private theorem stretch_origin (k : Nat) : stretch k (0,0)=(0,0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem size_pos {p : Site} (ne : p≠(0,0)) : 0<size p := by
  have h : 2*size p=p.1^2+p.2^2+(p.1-p.2)^2 := by dsimp [size,normSq]; grind
  have h1 := Int.sq_nonneg p.1
  have h2 := Int.sq_nonneg p.2
  have h3 := Int.sq_nonneg (p.1-p.2)
  apply Classical.byContradiction
  intro n
  have z1 : p.1*p.1=0 := by
    have t : p.1^2=0 := by omega
    simpa [Int.pow_succ] using t
  have z2 : p.2*p.2=0 := by
    have t : p.2^2=0 := by omega
    simpa [Int.pow_succ] using t
  exact ne (Prod.ext (by simpa using Int.mul_eq_zero.mp z1) (by simpa using Int.mul_eq_zero.mp z2))

/-- Opposite nonzero perturbations cannot both have squared norm at most the original. -/
theorem strict_variation (w h : Site) (nonzero : h≠(0,0)) :
    ¬(size (plus w h) ≤ size w ∧ size (minus w h) ≤ size w) := by
  have identity : size (plus w h)+size (minus w h)=2*size w+2*size h := by
    dsimp [size,normSq,plus,minus]
    grind
  have pos := size_pos nonzero
  omega

private theorem split_vector (o : Site) (k : Nat) (b c : Bool) (p q : Site) :
    vector o k (prepend b p) (prepend c q) =
      vector (plus o (stretch k (bitStep b c))) (k+1) p q := by
  have diff : minus (prepend b p) (prepend c q) = plus (bitStep b c) (step (minus p q)) := by
    apply Prod.ext <;> dsimp [minus,prepend,plus,step,bitStep] <;> omega
  unfold vector
  rw [diff,stretch_plus]
  apply Prod.ext <;> dsimp only [plus,stretch] <;> omega

theorem energy_split (o : Site) (k : Nat) (b c : Bool) (p q : Site) :
    energy o k (prepend b p) (prepend c q) =
      energy (plus o (stretch k (bitStep b c))) (k+1) p q :=
  congrArg size (split_vector o k b c p q)

/-- A move available at both endpoints gives two opposite perturbations. -/
theorem excludes_common_move (o : Site) (k : Nat) (p q e : Site) (hne : e≠(0,0)) :
    ¬(energy o k (plus p e) q ≤ energy o k p q ∧
      energy o k p (plus q e) ≤ energy o k p q) := by
  let w := vector o k p q
  let h := stretch k e
  have hz : h≠(0,0) := fun eq => hne (stretch_injective k (eq.trans (stretch_origin k).symm))
  have eq₁ : vector o k (plus p e) q = plus w h := by
    have d : minus (plus p e) q=plus (minus p q) e := by
      apply Prod.ext <;> dsimp [minus,plus] <;> omega
    change plus o (stretch k (minus (plus p e) q)) = plus (plus o (stretch k (minus p q))) (stretch k e)
    rw [d,stretch_plus]
    apply Prod.ext <;> dsimp only [plus] <;> omega
  have eq₂ : vector o k p (plus q e) = minus w h := by
    have d : plus (minus p (plus q e)) e = minus p q := by
      apply Prod.ext <;> dsimp [minus,plus] <;> omega
    have z := congrArg (stretch k) d
    rw [stretch_plus] at z
    have z1 := congrArg Prod.fst z
    have z2 := congrArg Prod.snd z
    apply Prod.ext <;> dsimp [w,h,vector,minus,plus] at z1 z2 ⊢ <;> omega
  intro ⟨ha,hb⟩
  apply strict_variation w h hz
  change size (vector o k (plus p e) q) ≤ size w at ha
  change size (vector o k p (plus q e)) ≤ size w at hb
  rw [eq₁] at ha
  rw [eq₂] at hb
  exact ⟨ha,hb⟩

def Top (o : Site) (k : Nat) (w v : List Bool) (s t : Tip) : Prop :=
  ∀ a b : List Bool, a.length=w.length → b.length=v.length → ∀ i j : Tip,
    energy o k (encode a i) (encode b j) ≤ energy o k (encode w s) (encode v t)

/-- Both binary words are complementary and their terminal tips differ. -/
theorem complement_of_top (o : Site) (k : Nat) (w v : List Bool) (s t : Tip)
    (length_eq : w.length=v.length) (top : Top o k w v s t) :
    v=w.map Bool.not ∧ s≠t := by
  induction w generalizing v o k with
  | nil =>
    cases v with
    | cons c v => simp at length_eq
    | nil =>
      refine ⟨rfl,?_⟩
      rintro rfl
      let u : Tip := if s=.origin then .unit else .origin
      let delta := minus (point u) (point s)
      have nz : delta ≠ (0,0) := by cases s <;> decide
      have add : plus (point s) delta=point u := by
        apply Prod.ext <;> dsimp [plus,minus,delta] <;> omega
      apply excludes_common_move o k (point s) (point s) delta nz
      rw [add]
      exact ⟨top [] [] rfl rfl u s,top [] [] rfl rfl s u⟩
  | cons b w ih =>
    cases v with
    | nil => simp at length_eq
    | cons c v =>
      have opposite : c=(!b) := by
        apply Classical.byContradiction
        intro h
        have equal : c=b := by cases c <;> cases b <;> simp_all
        subst c
        let delta := bitStep (!b) b
        have nz : delta≠(0,0) := by cases b <;> decide
        have add (z : Site) : plus (prepend b z) delta=prepend (!b) z := by
          apply Prod.ext <;> dsimp [plus,prepend,delta,bitStep] <;> omega
        apply excludes_common_move o k (prepend b (encode w s)) (prepend b (encode v t)) delta nz
        rw [add,add]
        exact ⟨top ((!b)::w) (b::v) rfl rfl s t,top (b::w) ((!b)::v) rfl rfl s t⟩
      let o' := plus o (stretch k (bitStep b c))
      have tail_top : Top o' (k+1) w v s t := by
        intro a d ha hd i j
        have h := top (b::a) (c::d) (by simp [ha]) (by simp [hd]) i j
        simpa only [encode,energy_split] using h
      obtain ⟨wv,st⟩ := ih o' (k+1) v (by simpa using length_eq) tail_top
      exact ⟨by simp [wv,opposite],st⟩

end Erdos132.EisensteinExtremalWords

#print axioms Erdos132.EisensteinExtremalWords.strict_variation
#print axioms Erdos132.EisensteinExtremalWords.complement_of_top
