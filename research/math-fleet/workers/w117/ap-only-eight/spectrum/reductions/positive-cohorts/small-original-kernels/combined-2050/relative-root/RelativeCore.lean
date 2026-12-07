import Mathlib.Tactic

/-! A positive unit-propagation certificate over explicit Boolean literals. -/
namespace W117Relative
abbrev Lit := Nat × Bool
abbrev Row := List Lit

def Atom (f : Nat → Bool) (l : Lit) : Prop := f l.1 = l.2
def Sat (f : Nat → Bool) (c : Row) : Prop := ∃ l ∈ c, Atom f l
def flip (l : Lit) : Lit := (l.1, !l.2)
def live (seen c : Row) : Row := c.filter fun l => decide (flip l ∉ seen)

private theorem incompatible {f : Nat → Bool} {l : Lit}
    (h : Atom f l) (n : Atom f (flip l)) : False := by
  rcases l with ⟨i,b⟩
  cases b <;> cases hval : f i <;> simp_all [Atom, flip]

theorem flip_of_not {f : Nat → Bool} {l : Lit}
    (h : ¬ Atom f l) : Atom f (flip l) := by
  rcases l with ⟨i,b⟩
  cases b <;> cases hval : f i <;> simp_all [Atom, flip]

private theorem live_sat {f : Nat → Bool} {seen c : Row}
    (hs : ∀ l ∈ seen, Atom f l) (hc : Sat f c) : Sat f (live seen c) := by
  obtain ⟨l, hl, val⟩ := hc
  have absent : flip l ∉ seen := fun hm => incompatible val (hs _ hm)
  exact ⟨l, List.mem_filter.mpr ⟨hl, by simp [absent]⟩, val⟩

def rup (seen : Row) : List Row → Bool
  | [] => false
  | c :: cs =>
    match live seen c with
    | [] => true
    | [l] => rup (l :: seen) cs
    | _ :: _ :: _ => false

def Many (f : Nat → Bool) : List Row → Prop
  | [] => True
  | c :: cs => Sat f c ∧ Many f cs

private theorem refutes (f : Nat → Bool) :
    ∀ (cs : List Row) (seen : Row), Many f cs →
      (∀ l ∈ seen, Atom f l) → rup seen cs = true → False := by
  intro cs
  induction cs with
  | nil =>
    intro seen h hs checked
    simp [rup] at checked
  | cons c cs ih =>
    intro seen h hs checked
    have valid : Sat f (live seen c) := live_sat hs h.1
    cases e : live seen c with
    | nil => simpa [Sat, e] using valid
    | cons l left =>
      cases left with
      | nil =>
        have chosen : Atom f l := by simpa [Sat, e] using valid
        apply ih (l :: seen) h.2
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | old
          · exact chosen
          · exact hs v old
        · simpa [rup, e] using checked
      | cons a tail => simp [rup, e] at checked

theorem entail (f : Nat → Bool) (target : Row) (hints : List Row)
    (check : rup (target.map flip) hints = true)
    (known : Many f hints) : Sat f target := by
  classical
  by_contra failed
  apply refutes f hints (target.map flip) known _ check
  intro l hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  exact flip_of_not fun h => failed ⟨x, hx, h⟩

end W117Relative
#print axioms W117Relative.entail
