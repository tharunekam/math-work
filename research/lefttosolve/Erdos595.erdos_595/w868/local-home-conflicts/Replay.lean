import Mathlib
set_option autoImplicit false
set_option warningAsError true
namespace Erdos595
def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i
end Erdos595


namespace W868.LocalHomeConflicts

open SimpleGraph

variable {V I : Type*}

/-- A home assignment is symmetric; the local labels need only separate
different homes that meet in an actual triangle, not every pair of homes. -/
def LocalSeparates (G : SimpleGraph V) (home : V → V → I)
    (tag : V → I → ℕ) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    tag x (home x y) = tag x (home x z) → home x y = home x z

/-- Internal home colourings are required to avoid triangles whose three
edges all belong to that home. -/
def HomeSafe (G : SimpleGraph V) (home : V → V → I)
    (d : V → V → ℕ) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    home x y = home x z → home x y = home y z →
    ¬ (d x y = d x z ∧ d x y = d y z)

section Ordered

variable [LinearOrder V]

def code (home : V → V → I) (tag : V → I → ℕ)
    (d : V → V → ℕ) (x y : V) : ℕ × ℕ × ℕ :=
  if x ≤ y then (tag x (home x y), tag y (home x y), d x y)
  else (tag y (home y x), tag x (home y x), d y x)

theorem code_symm (home : V → V → I) (tag : V → I → ℕ)
    (d : V → V → ℕ) (x y : V) :
    code home tag d x y = code home tag d y x := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [code, h.le, not_le_of_gt h]
  · rfl
  · simp [code, h.le, not_le_of_gt h]

theorem ordered_safe (G : SimpleGraph V) (home : V → V → I)
    (tag : V → I → ℕ) (d : V → V → ℕ)
    (hsym : ∀ x y, home x y = home y x)
    (localSep : LocalSeparates G home tag) (internal : HomeSafe G home d)
    {x y z : V} (hxy : x ≤ y) (hyz : y ≤ z)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    ¬ (code home tag d x y = code home tag d x z ∧
      code home tag d x y = code home tag d y z) := by
  rintro ⟨a,b⟩
  have hxz := hxy.trans hyz
  simp only [code, hxy, hxz, hyz, ite_true] at a b
  have e : home x y = home x z :=
    localSep x y z xy xz yz (congrArg Prod.fst a)
  have c := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) (a.symm.trans b)
  have f : home z x = home z y := localSep z x y xz.symm yz.symm xy (by
    rw [hsym z x, hsym z y]
    exact c)
  have g : home x y = home y z := e.trans (by
    rw [← hsym z x, ← hsym z y]
    exact f)
  exact internal x y z xy xz yz e g
    ⟨congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) a,
     congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) b⟩

end Ordered

/-- A symmetric edge-home assignment, separated locally at every triangle,
combines the internal home colours into a countable triangle-free cover. -/
theorem countable_cover (G : SimpleGraph V) (home : V → V → I)
    (tag : V → I → ℕ) (d : V → V → ℕ)
    (hsym : ∀ x y, home x y = home y x)
    (localSep : LocalSeparates G home tag) (internal : HomeSafe G home d) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let _ : LinearOrder V := IsWellOrder.linearOrder (WellOrderingRel : V → V → Prop)
  let paint (x y : V) := Encodable.encode (code home tag d x y)
  let H (n : ℕ) : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ paint x y = n
    symm := ⟨by
      intro x y h
      exact ⟨h.1.symm, by simpa only [paint, code_symm home tag d y x] using h.2⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro n t ht
    have impossible {x y z : V} (xy : x < y) (yz : y < z)
        (exy : (H n).Adj x y) (exz : (H n).Adj x z)
        (eyz : (H n).Adj y z) : False := by
      apply ordered_safe G home tag d hsym localSep internal xy.le yz.le exy.1 exz.1 eyz.1
      exact ⟨Encodable.encode_injective (exy.2.trans exz.2.symm),
        Encodable.encode_injective (exy.2.trans eyz.2.symm)⟩
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    rcases lt_or_gt_of_ne xy.1.ne with a | a
    · rcases lt_or_gt_of_ne yz.1.ne with b | b
      · exact impossible a b xy xz yz
      · rcases lt_or_gt_of_ne xz.1.ne with c | c
        · exact impossible c b xz xy yz.symm
        · exact impossible c a xz.symm yz.symm xy
    · rcases lt_or_gt_of_ne xz.1.ne with c | c
      · exact impossible a c xy.symm yz xz
      · rcases lt_or_gt_of_ne yz.1.ne with b | b
        · exact impossible b c yz xy.symm xz.symm
        · exact impossible b a yz.symm xz.symm xy.symm
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro h
      exact ⟨paint x y,h,rfl⟩
    · rintro ⟨n,h⟩
      exact h.1

/-- Countable covers of arbitrary edge-containing pieces glue whenever
countable local labels separate the homes that meet in each triangle. -/
theorem cover_from_homes (G : SimpleGraph V) (pieces : I → SimpleGraph V)
    (home : V → V → I) (tag : V → I → ℕ)
    (hsym : ∀ x y, home x y = home y x)
    (assigned : ∀ x y, G.Adj x y → (pieces (home x y)).Adj x y)
    (covers : ∀ i, Erdos595.IsCountableUnionOfTriangleFree (pieces i))
    (localSep : LocalSeparates G home tag) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  choose layer free union using covers
  have exists_layer (i : I) {x y : V} (h : (pieces i).Adj x y) :
      ∃ n, (layer i n).Adj x y := by
    rw [union i, SimpleGraph.iSup_adj] at h
    exact h
  let d (x y : V) : ℕ :=
    if h : G.Adj x y then Nat.find (exists_layer (home x y) (assigned x y h)) else 0
  have chosen (x y : V) (h : G.Adj x y) : (layer (home x y) (d x y)).Adj x y := by
    simp only [d, h, dite_true]
    exact Nat.find_spec (exists_layer (home x y) (assigned x y h))
  apply countable_cover G home tag d hsym localSep
  intro x y z xy xz yz hx hy same
  have a := chosen x y xy
  have b := chosen x z xz
  have c := chosen y z yz
  rw [← hx, ← same.1] at b
  rw [← hy, ← same.2] at c
  exact free (home x y) (d x y) {x,y,z}
    (is3Clique_iff.mpr ⟨x,y,z,a,b,c,rfl⟩)

end W868.LocalHomeConflicts

#print axioms W868.LocalHomeConflicts.code_symm
#print axioms W868.LocalHomeConflicts.ordered_safe
#print axioms W868.LocalHomeConflicts.countable_cover
#print axioms W868.LocalHomeConflicts.cover_from_homes
