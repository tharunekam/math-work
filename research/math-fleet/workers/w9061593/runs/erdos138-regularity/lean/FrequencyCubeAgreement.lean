import IntrinsicFrequencyQuads

namespace E138Regularity.Higher
open Classical

def FrequencyCubeBits : ℕ → Type
  | 0 => Unit
  | m+1 => Bool × FrequencyCubeBits m

def frequencyCubeAlternate {H : Type*} [AddCommGroup H] :
    (m : ℕ) → (FrequencyCubeBits m → H) → H
  | 0, f => f ()
  | m+1, f => frequencyCubeAlternate m (fun w => f (true,w)) -
      frequencyCubeAlternate m (fun w => f (false,w))

private theorem alternate_sub {H : Type*} [AddCommGroup H] (m : ℕ) (f g : FrequencyCubeBits m → H) :
    frequencyCubeAlternate m (fun v => f v-g v) = frequencyCubeAlternate m f-frequencyCubeAlternate m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [frequencyCubeAlternate,ih]
    abel

def frequencyConfigurationRespects {H : Type*} [AddCommGroup H] :
    (m : ℕ) → (FrequencyCubeBits m → FrequencyCubeBits m → H) → Prop
  | 0, _ => True
  | m+1, F =>
      (∀ v w, F (true,v) (true,w)+F (false,v) (false,w)=
        F (false,v) (true,w)+F (true,v) (false,w)) ∧
      ∀ a b : Bool, frequencyConfigurationRespects m (fun v w => F (a,v) (b,w))

/-- Sliding a cube along the coordinate directions of a fully respected
configuration leaves its mixed alternating frequency difference invariant. -/
theorem frequency_cube_translation_equal {H : Type*} [AddCommGroup H] (m : ℕ)
    (F : FrequencyCubeBits m → FrequencyCubeBits m → H) (law : frequencyConfigurationRespects m F)
    (u v : FrequencyCubeBits m) :
    frequencyCubeAlternate m (F u) = frequencyCubeAlternate m (F v) := by
  induction m with
  | zero =>
    have eq : u=v := Subsingleton.elim _ _
    rw [eq]
  | succ m ih =>
    rcases u with ⟨a,u⟩
    rcases v with ⟨b,v⟩
    have shift (h : Bool) := ih (fun u w => F (a,u) (h,w)) (law.2 a h) u v
    change frequencyCubeAlternate m (fun w => F (a,u) (true,w)) -
      frequencyCubeAlternate m (fun w => F (a,u) (false,w)) =
      frequencyCubeAlternate m (fun w => F (b,v) (true,w)) -
      frequencyCubeAlternate m (fun w => F (b,v) (false,w))
    rw [shift true,shift false,← alternate_sub,← alternate_sub]
    apply congrArg (frequencyCubeAlternate m)
    funext w
    have d : F (true,v) (true,w)-F (true,v) (false,w)=F (false,v) (true,w)-F (false,v) (false,w) :=
      sub_eq_sub_iff_add_eq_add.mpr (law.1 v w)
    cases a <;> cases b <;> first | rfl | exact d | exact d.symm

def frequencyAxisValue {G : Type*} [AddCommGroup G] (r g h : G) (a b : Bool) : G :=
  r+(if a then g else 0)+(if b then h else 0)

def cyclicFrequencyGrid {G : Type*} [AddCommGroup G] :
    (m : ℕ) → (Fin m → G) → (Fin m → G) → (Fin m → G) →
    FrequencyCubeBits m → FrequencyCubeBits m → (Fin m → G)
  | 0,r,_,_,_,_ => r
  | m+1,r,g,h,a,b => Fin.cons (frequencyAxisValue (r 0) (g 0) (h 0) a.1 b.1)
      (cyclicFrequencyGrid m (Fin.tail r) (Fin.tail g) (Fin.tail h) a.2 b.2)

theorem frequency_cons_zero {G : Type*} {n : ℕ} (z a : G) (t : Fin n → G) :
    Function.update (Fin.cons z t) 0 a=Fin.cons a t := by
  funext j
  refine Fin.cases (by simp) (fun i => ?_) j
  simp

theorem frequency_cons_succ {G : Type*} {n : ℕ} (z a : G) (t : Fin n → G) (i : Fin n) :
    Function.update (Fin.cons z t) i.succ a=Fin.cons z (Function.update t i a) := by
  funext j
  refine Fin.cases (by simp) (fun l => ?_) j
  by_cases e : l=i
  · subst l
    simp
  · have ne : l.succ ≠ i.succ := fun h => e (Fin.succ_inj.mp h)
    simp [ne,e]

theorem frequency_tail_axis_law {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (A : (Fin (n+1) → G) → Prop) (φ : (Fin (n+1) → G) → H)
    (laws : IntrinsicFrequencyQuads A φ) (z : G) :
    IntrinsicFrequencyQuads (fun t => A (Fin.cons z t)) (fun t => φ (Fin.cons z t)) := by
  intro i t a b c d balance ha hb hc hd
  have h := laws i.succ (Fin.cons z t) a b c d balance
  simp only [frequency_cons_succ] at h
  exact h ha hb hc hd

/-- Every complete product of additive parallelograms inside the common
domain respects all face relations required for cube-pair agreement. -/
theorem frequency_grid_respected {G H : Type*} [AddCommGroup G] [AddCommGroup H] (m : ℕ)
    (A : (Fin m → G) → Prop) (φ : (Fin m → G) → H) (laws : IntrinsicFrequencyQuads A φ)
    (r g h : Fin m → G) (inside : ∀ a b, A (cyclicFrequencyGrid m r g h a b)) :
    frequencyConfigurationRespects m (fun a b => φ (cyclicFrequencyGrid m r g h a b)) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    constructor
    · intro v w
      let V := cyclicFrequencyGrid m (Fin.tail r) (Fin.tail g) (Fin.tail h) v w
      let z := frequencyAxisValue (r 0) (g 0) (h 0)
      have sq : z true true+z false false=z false true+z true false := by
        dsimp [z,frequencyAxisValue]
        abel
      have q := laws 0 (Fin.cons (r 0) V) (z true true) (z false false) (z false true) (z true false) sq
      simp only [frequency_cons_zero] at q
      exact q (inside (true,v) (true,w)) (inside (false,v) (false,w))
        (inside (false,v) (true,w)) (inside (true,v) (false,w))
    · intro a b
      let z := frequencyAxisValue (r 0) (g 0) (h 0) a b
      apply ih (fun t => A (Fin.cons z t)) (fun t => φ (Fin.cons z t)) (frequency_tail_axis_law A φ laws z)
        (Fin.tail r) (Fin.tail g) (Fin.tail h)
      exact fun v w => inside (a,v) (b,w)

end E138Regularity.Higher
