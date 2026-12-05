import PackedCover
import PinnedStart
namespace Green14Packed.Sweep.Iteration

def stripes (w l : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => stripes w l n ||| (1 <<< (n*w+l))

theorem stripes_hit (w l n p : Nat) (hp : p<n) :
    (stripes w l n).testBit (p*w+l) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stripes, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : p=n
    · subst p
      right
      simp [Nat.testBit_shiftLeft]
    · exact Or.inl (ih (by omega))

def planeFits (plane pattern known : Nat) : Bool :=
  let selected := plane &&& pattern
  selected &&& known == selected

theorem planeFits_hit {plane pattern known i : Nat}
    (fits : planeFits plane pattern known = true)
    (hit : plane.testBit i = true) (present : pattern.testBit i = true) :
    known.testBit i = true := by
  have eq : plane &&& pattern &&& known = plane &&& pattern := beq_iff_eq.mp fits
  have hi := congrArg (fun z : Nat => z.testBit i) eq
  simpa [Nat.testBit_and, hit, present] using hi

def fastCover (w r b : Nat) : CubeCover → State → Bool
  | .leaf l, s =>
    let mask := stripes w l 218
    decide (l < w) && planeFits r mask s.red && planeFits b mask s.blue
  | .split p t f, s =>
    fastCover w r b t (paint w s p true) && fastCover w r b f (paint w s p false)

def uniform (w : Nat) (c : Nat → Bool) (s : State) : Prop :=
  ∀ l, l < w → Realizes w l c s

theorem fastCover_sound {w r b : Nat} {c : Nat → Bool}
    (tree : CubeCover) (s : State) (ok : fastCover w r b tree s = true)
    (good : uniform w c s) : ∃ l, l<w ∧ Realizes w l c (packedStart w r b) := by
  induction tree generalizing s with
  | leaf l =>
    simp only [fastCover, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hl,hr⟩,hb⟩ := ok
    have selected := good l hl
    have compatible : LaneCompatible w l c r b := by
      intro p hp
      have present := stripes_hit w l 218 p hp
      exact ⟨fun hit => (selected.1 p (planeFits_hit hr hit present)).2,
             fun hit => (selected.2.1 p (planeFits_hit hb hit present)).2⟩
    obtain ⟨red,blue⟩ := clip_planes hl compatible
    exact ⟨l, hl, red, blue, by simpa [packedStart] using lowMask_lane hl 0 1⟩
  | split p t f tr fr =>
    rw [fastCover, Bool.and_eq_true] at ok
    have next : uniform w c (paint w s p (c p.val)) := fun l hl => paint_realizes hl (good l hl) p
    cases h : c p.val with
    | true => rw [h] at next; exact tr _ ok.1 next
    | false => rw [h] at next; exact fr _ ok.2 next

def pinWidth (w : Nat) : List (Fin 218 × Bool) → State → State
  | [], s => s
  | (p,v)::tail, s => pinWidth w tail (paint w s p v)

theorem pinWidth_sound (w : Nat) {c : Nat → Bool} (pins : List (Fin 218 × Bool)) (s : State)
    (colors : agrees c pins) (good : uniform w c s) : uniform w c (pinWidth w pins s) := by
  induction pins generalizing s with
  | nil => exact good
  | cons pc more ih =>
    rcases pc with ⟨p,v⟩
    have current : c p.val = v := colors (p,v) (by simp)
    have next : uniform w c (paint w s p (c p.val)) := fun l hl => paint_realizes hl (good l hl) p
    rw [current] at next
    exact ih _ (fun q hq => colors q (List.mem_cons_of_mem _ hq)) next

theorem uniform_seed (w : Nat) (c : Nat → Bool) : uniform w c ⟨0,0,lowMask (1*w)⟩ := by
  intro l hl
  exact ⟨plane_zero w l c true, plane_zero w l c false, by simpa using lowMask_lane hl 0 1⟩

#print axioms fastCover_sound
#print axioms pinWidth_sound
end Green14Packed.Sweep.Iteration
