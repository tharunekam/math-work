import Mathlib

/-! Reflection of the sixteen labels preserves the packet axiom, monochromatic
subsets, endpoint spans, and both ordered chain sizes. -/
namespace H3Reflection

abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool

def rev (a : Point) : Point := ⟨15 - a.val, by omega⟩

@[simp] theorem rev_rev (a : Point) : rev (rev a) = a := by
  apply Fin.ext
  change 15 - (15 - a.val) = a.val
  omega

theorem lt_rev {a b : Point} (h : a < b) : rev b < rev a := by
  change a.val < b.val at h
  change 15 - b.val < 15 - a.val
  omega

theorem le_rev {a b : Point} (h : a ≤ b) : rev b ≤ rev a := by
  change 15 - b.val ≤ 15 - a.val
  exact Nat.sub_le_sub_left h 15

def reflected (g : Coloring) (a b c : Point) : Bool := g (rev c) (rev b) (rev a)

def Packet (g : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem packet_reflected {g : Coloring} (hp : Packet g) : Packet (reflected g) := by
  intro a b c d ab bc cd
  rcases hp (rev d) (rev c) (rev b) (rev a) (lt_rev cd) (lt_rev bc) (lt_rev ab)
    with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · exact Or.inr (Or.inr ⟨q.symm,p.symm⟩)
  · exact Or.inr (Or.inl ⟨q.symm,p.symm⟩)
  · exact Or.inl ⟨q.symm,p.symm⟩

def mirrorSet (s : Finset Point) : Finset Point := s.image rev

@[simp] theorem mem_mirror {x : Point} {s : Finset Point} :
    x ∈ mirrorSet s ↔ rev x ∈ s := by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    simpa using ha
  · intro hx
    exact Finset.mem_image.mpr ⟨_,hx,rev_rev x⟩

@[simp] theorem card_mirror (s : Finset Point) : (mirrorSet s).card = s.card := by
  apply Finset.card_image_of_injective
  intro a b h
  simpa using congrArg rev h

def Mono (g : Coloring) (s : Finset Point) (v : Bool) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → g a b c = v

def Chain (g : Coloring) (s : Finset Point) (v : Bool) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c →
    (∀ x ∈ s, a < x → x < c → x = b) → g a b c = v

theorem mono_reflected {g : Coloring} {s : Finset Point} {v : Bool}
    (hm : Mono g s v) : Mono (reflected g) (mirrorSet s) v := by
  intro a ha b hb c hc ab bc
  exact hm _ (mem_mirror.mp hc) _ (mem_mirror.mp hb) _ (mem_mirror.mp ha)
    (lt_rev bc) (lt_rev ab)

theorem chain_reflected {g : Coloring} {s : Finset Point} {v : Bool}
    (hm : Chain g s v) : Chain (reflected g) (mirrorSet s) v := by
  intro a ha b hb c hc ab bc adjacent
  apply hm _ (mem_mirror.mp hc) _ (mem_mirror.mp hb) _ (mem_mirror.mp ha)
    (lt_rev bc) (lt_rev ab)
  intro x hx hcx hxa
  have hx' : rev x ∈ mirrorSet s := mem_mirror.mpr (by simpa using hx)
  have e := adjacent (rev x) hx' (by simpa using lt_rev hxa) (by simpa using lt_rev hcx)
  simpa using congrArg rev e

def JoinedAt (g : Coloring) (lo hi : Point) (n m : Nat) : Prop :=
  ∃ A B : Finset Point, lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    Chain g A false ∧ Chain g B true ∧ A.card = n ∧ B.card = m

theorem joined_reflected {g : Coloring} {lo hi : Point} {n m : Nat}
    (h : JoinedAt g lo hi n m) : JoinedAt (reflected g) (rev hi) (rev lo) n m := by
  obtain ⟨A,B,lh,la,lb,ha,hb,bounds,ca,cb,sa,sb⟩ := h
  refine ⟨mirrorSet A,mirrorSet B,lt_rev lh,by simpa using ha,by simpa using hb,
    by simpa using la,by simpa using lb,?_,chain_reflected ca,chain_reflected cb,
    by simpa using sa,by simpa using sb⟩
  intro x hx
  obtain ⟨l,u⟩ := bounds (rev x) (by simpa only [Finset.mem_union,mem_mirror] using hx)
  exact ⟨by simpa using le_rev u,by simpa using le_rev l⟩

theorem span_reflected (lo hi : Point) :
    (rev lo).val - (rev hi).val = hi.val - lo.val := by
  change 15 - lo.val - (15 - hi.val) = hi.val - lo.val
  omega

def Pins (g : Coloring) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = true ∧ g 5 6 7 = false ∧ g 8 9 10 = false ∧
  g 2 3 4 = false ∧ g 11 12 13 = true ∧ g 7 8 10 = false ∧ g 4 5 6 = true

theorem reflected_pins (g : Coloring) : Pins (reflected g) ↔
    g 7 8 9 = true ∧ g 6 7 8 = true ∧ g 8 9 10 = false ∧ g 5 6 7 = false ∧
    g 11 12 13 = false ∧ g 2 3 4 = true ∧ g 5 7 8 = false ∧ g 9 10 11 = true := by
  rfl

@[simp] theorem reflected_twice (g : Coloring) : reflected (reflected g) = g := by
  funext a b c
  simp [reflected]

def HasMono (g : Coloring) (v : Bool) (n : Nat) : Prop :=
  ∃ s : Finset Point, s.card = n ∧ Mono g s v

def HasJoined (g : Coloring) (n m : Nat) : Prop :=
  ∃ lo hi, JoinedAt g lo hi n m

theorem hasMono_reflected {g : Coloring} {v : Bool} {n : Nat}
    (h : HasMono g v n) : HasMono (reflected g) v n := by
  obtain ⟨s,card,mono⟩ := h
  exact ⟨_,(card_mirror s).trans card,mono_reflected mono⟩

theorem hasJoined_reflected {g : Coloring} {n m : Nat} (h : HasJoined g n m) :
    HasJoined (reflected g) n m := by
  obtain ⟨lo,hi,j⟩ := h
  exact ⟨rev hi,rev lo,joined_reflected j⟩

def Solves (P : Coloring → Prop) : Prop :=
  ∀ g, Packet g → ¬ HasMono g true 5 → HasMono g false 5 → ¬ HasMono g false 6 →
    P g → HasJoined g 4 4 ∨ HasJoined g 5 3

theorem solves_reflected (P : Coloring → Prop) (h : Solves P) :
    Solves (fun g => P (reflected g)) := by
  intro g hp no5 some5 no6 pins
  have hn5 : ¬ HasMono (reflected g) true 5 := fun e => no5 (by simpa using hasMono_reflected e)
  have hn6 : ¬ HasMono (reflected g) false 6 := fun e => no6 (by simpa using hasMono_reflected e)
  rcases h _ (packet_reflected hp) hn5 (hasMono_reflected some5) hn6 pins with j | j
  · exact Or.inl (by simpa using hasJoined_reflected j)
  · exact Or.inr (by simpa using hasJoined_reflected j)

end H3Reflection
