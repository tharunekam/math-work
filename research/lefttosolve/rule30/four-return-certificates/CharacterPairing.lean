prelude
import WordCharacterCoordinates

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

def dot : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0,_,_ => false
  | n+1,a,b => dot n a b ⊻ (a n && b n)

private theorem shuffle_and (a b c d k : Bool) :
    (a ⊻ b) ⊻ (k && (c ⊻ d)) = (a ⊻ (k && c)) ⊻ (b ⊻ (k && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> rfl

theorem dot_add (w : Nat) (t a b : Nat → Bool) :
    dot w t (fun j => a j ⊻ b j)=dot w t a ⊻ dot w t b := by
  induction w with
  | zero => rfl
  | succ w ih =>
    change dot w t (fun j => a j ⊻ b j) ⊻ (t w && (a w ⊻ b w)) = _
    rw [ih]
    exact shuffle_and _ _ _ _ _

theorem dot_zero (w : Nat) (t : Nat → Bool) : dot w t (fun _ => false)=false := by
  induction w with
  | zero => rfl
  | succ w ih => change dot w t _ ⊻ (t w && false) = false; rw [ih]; cases t w <;> rfl

theorem dot_only (w i : Nat) (b : Bool) (t : Nat → Bool) :
    dot w t (fun j => if j=i then b else false) = if i<w then t i && b else false := by
  induction w with
  | zero => rfl
  | succ w ih =>
    change dot w t _ ⊻ (t w && (if w=i then b else false)) = _
    rw [ih]
    by_cases h : i=w
    · subst i
      simp
    · by_cases lt : i<w
      · simp [lt,Ne.symm h,show i<w+1 by omega]
      · simp [lt,Ne.symm h,show ¬i<w+1 by omega]

theorem coordinate_eq : ∀ (j i : Nat) (s : Support),
    coordinate j ⟨i,s⟩ = (if j=i then tag ⟨i,s⟩ else false)
  | 0,0,_ => rfl
  | 0,_+1,_ => rfl
  | _+1,0,_ => rfl
  | j+1,i+1,s => by
    change coordinate j ⟨i,s⟩ = _
    rw [coordinate_eq]
    by_cases h : j=i
    · subst j; simp [tag]
    · simp [h, show j+1≠i+1 by omega]

def weights (w : Nat) (χ : Gate → Bool) (i : Nat) : Bool :=
  χ ⟨i,alternating true (w-(i+1))⟩

theorem gate_pairing (w : Nat) (χ : Gate → Bool) (h : respects w χ) (g : Gate) (hg : Gate.valid w g) :
    χ g = dot w (weights w χ) (fun j => coordinate j g) := by
  obtain ⟨i,s⟩ := g
  have hw := hg.1
  change i+1+s.length=w at hw
  have he : (fun j => coordinate j ⟨i,s⟩) = (fun j => if j=i then tag ⟨i,s⟩ else false) :=
    funext fun j => coordinate_eq j i s
  rw [he,dot_only,if_pos (show i<w by omega)]
  change χ ⟨i,s⟩ = (weights w χ i && decide (s=alternating true s.length))
  by_cases ha : s=alternating true s.length
  · simp only [decide_eq_true ha,Bool.and_true,weights]
    exact congrArg (fun m => χ ⟨i,m⟩) (ha.trans (congrArg (alternating true) (by omega)))
  · rw [decide_eq_false ha,Bool.and_false]
    exact vanishing_charge w χ h _ hg ha

theorem word_pairing (w : Nat) (χ : Gate → Bool) (h : respects w χ) :
    ∀ l, All (Gate.valid w) l → signature χ l = dot w (weights w χ) (fun j => signature (coordinate j) l)
  | [],_ => (dot_zero w _).symm
  | g::gs,hg => by
    change χ g ⊻ signature χ gs = dot w _ (fun j => coordinate j g ⊻ signature (coordinate j) gs)
    rw [dot_add,←gate_pairing w χ h g (hg g (.head _)),←word_pairing w χ h gs (fun _ hv => hg _ (.tail _ hv))]

theorem detect_every_character (w : Nat) (χ : Gate → Bool) (hc : respects w χ)
    (wordFor : Nat → List Gate) (valid : ∀ i, i<w → All (Gate.valid w) (wordFor i))
    (response : ∀ i, i<w → ∀ j, signature (coordinate j) (wordFor i)=(if j=i then true else false))
    (vanish : ∀ i, i<w → signature χ (wordFor i)=false) :
    ∀ g, Gate.valid w g → χ g=false := by
  have hz : ∀ i, i<w → weights w χ i=false := by
    intro i hi
    have eq := word_pairing w χ hc (wordFor i) (valid i hi)
    rw [vanish i hi, funext (response i hi),dot_only,if_pos hi,Bool.and_true] at eq
    exact eq.symm
  intro g hg
  obtain ⟨i,s⟩ := g
  rw [gate_pairing w χ hc _ hg, funext (fun j => coordinate_eq j i s),dot_only]
  have hh : i+1+s.length=w := hg.1
  rw [if_pos (show i<w by omega),hz i (by omega)]
  rfl

#print axioms gate_pairing
#print axioms word_pairing
#print axioms detect_every_character

end Rule30Control
