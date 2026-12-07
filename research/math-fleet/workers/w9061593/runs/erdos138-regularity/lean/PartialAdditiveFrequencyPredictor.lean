import AnchoredFrequencyCocycle

namespace E138Regularity.Higher
open Classical

def CompleteFrequencyCube {G : Type*} [AddCommGroup G] {m : ℕ}
    (A : (Fin m → G) → Prop) (s h : Fin m → G) : Prop :=
  ∀ z, A (frequencyCubePoint m s h z)

/-- Replacing any collection of sides by zero keeps every remaining corner
among the corners of the original anchored cube. -/
theorem anchored_subcube_points {G : Type*} [AddCommGroup G] (m : ℕ)
    (s h h' : Fin m → G) (smaller : ∀ i, h' i=0 ∨ h' i=h i) (z : FrequencyCubeBits m) :
    ∃ w, frequencyCubePoint m s h' z=frequencyCubePoint m s h w := by
  induction m with
  | zero => exact ⟨(),rfl⟩
  | succ m ih =>
    rcases z with ⟨b,z⟩
    obtain ⟨w,tailEq⟩ := ih (Fin.tail s) (Fin.tail h) (Fin.tail h') (fun i => smaller i.succ) z
    rcases smaller 0 with zero | kept
    · refine ⟨(false,w),?_⟩
      cases b <;> simp [frequencyCubePoint,zero,tailEq]
    · refine ⟨(b,w),?_⟩
      simp only [frequencyCubePoint,kept,tailEq]

theorem anchored_cube_domain_downward {G : Type*} [AddCommGroup G] (m : ℕ)
    (A : (Fin m → G) → Prop) (s h h' : Fin m → G) (present : CompleteFrequencyCube A s h)
    (smaller : ∀ i, h' i=0 ∨ h' i=h i) : CompleteFrequencyCube A s h' := by
  intro z
  obtain ⟨w,eq⟩ := anchored_subcube_points m s h h' smaller z
  rw [eq]
  exact present w

private theorem alternate_add {H : Type*} [AddCommGroup H] (m : ℕ) (f g : FrequencyCubeBits m → H) :
    frequencyCubeAlternate m (fun z => f z+g z)=frequencyCubeAlternate m f+frequencyCubeAlternate m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [frequencyCubeAlternate,ih]
    abel

private theorem balance_sub {H : Type*} [AddCommGroup H] {x y z w : H} (e : x+y=z+w) :
    x-y=(z-y)+(w-y) := by
  calc
    x-y = (x+y)-(y+y) := by abel
    _ = (z+w)-(y+y) := congrArg (fun a => a-(y+y)) e
    _ = _ := by abel

private theorem complete_cube_cons {G : Type*} [AddCommGroup G] {m : ℕ}
    (A : (Fin (m+1) → G) → Prop) (x a : G) (t z : Fin m → G) :
    CompleteFrequencyCube A (Fin.cons x t) (Fin.cons a z) ↔
      CompleteFrequencyCube (fun r => A (Fin.cons x r)) t z ∧
      CompleteFrequencyCube (fun r => A (Fin.cons (x+a) r)) t z := by
  constructor
  · intro hp
    constructor
    · intro u
      simpa only [frequencyCubePoint,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,if_false,add_zero]
        using hp (false,u)
    · intro u
      simpa only [frequencyCubePoint,Fin.cons_zero,Fin.tail_cons,if_true]
        using hp (true,u)
  · rintro ⟨first,last⟩ ⟨b,u⟩
    cases b
    · simpa only [frequencyCubePoint,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,if_false,add_zero]
        using first u
    · simpa only [frequencyCubePoint,Fin.cons_zero,Fin.tail_cons,if_true] using last u

private theorem anchored_head_additive {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {m : ℕ} (A : (Fin (m+1) → G) → Prop) (φ : (Fin (m+1) → G) → H) (laws : IntrinsicFrequencyQuads A φ)
    (x a b : G) (s h : Fin m → G)
    (ha : CompleteFrequencyCube A (Fin.cons x s) (Fin.cons a h))
    (hb : CompleteFrequencyCube A (Fin.cons x s) (Fin.cons b h))
    (hc : CompleteFrequencyCube A (Fin.cons x s) (Fin.cons (a+b) h)) :
    frequencyCubeValue (m+1) φ (Fin.cons x s) (Fin.cons (a+b) h)=
      frequencyCubeValue (m+1) φ (Fin.cons x s) (Fin.cons a h)+
      frequencyCubeValue (m+1) φ (Fin.cons x s) (Fin.cons b h) := by
  have ea := (complete_cube_cons A x a s h).mp ha
  have eb := (complete_cube_cons A x b s h).mp hb
  have ec := (complete_cube_cons A x (a+b) s h).mp hc
  let K (u : G) (v : FrequencyCubeBits m) := φ (Fin.cons u (frequencyCubePoint m s h v))
  have each (v : FrequencyCubeBits m) : K (x+(a+b)) v+K x v=K (x+a) v+K (x+b) v := by
    let t := frequencyCubePoint m s h v
    have law := laws 0 (Fin.cons x t) (x+(a+b)) x (x+a) (x+b) (by abel)
    simp only [frequency_cons_zero] at law
    exact law (ec.2 v) (ea.1 v) (ea.2 v) (eb.2 v)
  have summed := congrArg (frequencyCubeAlternate m) (funext each)
  rw [alternate_add,alternate_add] at summed
  simp only [frequency_cube_cons_value]
  exact balance_sub summed

/-- The anchored mixed-difference predictor is separately additive on
its entire partial domain of complete side vectors. For a coordinate
a,b,a+b only the three anchored cubes are required to be present. -/
theorem anchored_frequency_partial_additivity {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (m : ℕ) (A : (Fin m → G) → Prop) (φ : (Fin m → G) → H) (laws : IntrinsicFrequencyQuads A φ)
    (s h : Fin m → G) (i : Fin m) (a b : G)
    (ha : CompleteFrequencyCube A s (Function.update h i a))
    (hb : CompleteFrequencyCube A s (Function.update h i b))
    (hc : CompleteFrequencyCube A s (Function.update h i (a+b))) :
    frequencyCubeValue m φ s (Function.update h i (a+b)) =
      frequencyCubeValue m φ s (Function.update h i a)+frequencyCubeValue m φ s (Function.update h i b) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    let headTail (r : Fin (m+1) → G) : Fin.cons (r 0) (Fin.tail r)=r := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    obtain ⟨x,s',rfl⟩ : ∃ x : G, ∃ t : Fin m → G, s=Fin.cons x t :=
      ⟨s 0,Fin.tail s,(headTail s).symm⟩
    obtain ⟨v,h',rfl⟩ : ∃ v : G, ∃ t : Fin m → G, h=Fin.cons v t :=
      ⟨h 0,Fin.tail h,(headTail h).symm⟩
    cases i using Fin.cases with
    | zero =>
      simp only [frequency_cons_zero] at ha hb hc ⊢
      exact anchored_head_additive A φ laws x a b s' h' ha hb hc
    | succ j =>
      simp only [frequency_cons_succ,complete_cube_cons] at ha hb hc
      simp only [frequency_cons_succ,frequency_cube_cons_value]
      have left := ih (fun r => A (Fin.cons (x+v) r)) (fun r => φ (Fin.cons (x+v) r))
        (frequency_tail_axis_law A φ laws (x+v)) s' h' j ha.2 hb.2 hc.2
      have right := ih (fun r => A (Fin.cons x r)) (fun r => φ (Fin.cons x r))
        (frequency_tail_axis_law A φ laws x) s' h' j ha.1 hb.1 hc.1
      rw [left,right]
      abel

end E138Regularity.Higher
