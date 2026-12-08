import LiftCliqueCertificate

namespace Erdos132.FiveAdicRingCertificate

abbrev Site := Fin 625

/-- A point has two coordinates in Z/25, coded by x+25y. -/
def ringNorm (a b : Site) : ℕ :=
  let x := (25+a.val%25-b.val%25)%25
  let y := (25+a.val/25-b.val/25)%25
  (x*x+2*y*y)%25

def edge (mask : ℕ) (a b : Site) : Bool := mask.testBit (ringNorm a b)

def candidates (mask : ℕ) : List Site :=
  (List.finRange 625).filter (fun p => edge mask 0 p && edge mask 1 p)

structure Paint where
  palette : ℕ
  colors : ℕ

def ink (paint : ℕ) (p : Site) : Fin 16 :=
  ⟨(paint >>> (4*p.val))%16,Nat.mod_lt _ (by decide)⟩

/-- Verify the actual edges and coloring; the bit-packed witness itself
carries no assumptions about the existence or output of a search. -/
def check (row : Paint) : Bool :=
  let vertices := candidates row.palette
  vertices.all fun x => vertices.all fun y =>
    !(edge row.palette x y) || decide (ink row.colors x ≠ ink row.colors y)

theorem card_of_checked (row : Paint) (accepted : check row = true)
    (s : Finset Site) (zero : 0 ∈ s) (one : 1 ∈ s)
    (compatible : Erdos132.LiftCliqueCertificate.Compatible (edge row.palette) s) :
    s.card ≤ 18 := by
  let L := (candidates row.palette).toFinset
  let rem := (s.erase 0).erase 1
  have smallSet : rem ⊆ s := fun _ hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have subset : rem ⊆ L := by
    intro x hx
    have outer := Finset.mem_erase.mp hx
    have inner := Finset.mem_erase.mp outer.2
    have e₀ := compatible 0 zero x inner.2 inner.1.symm
    have e₁ := compatible 1 one x inner.2 outer.1.symm
    simp [L,candidates,e₀,e₁]
  have proper : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → edge row.palette x y = true →
      ink row.colors x ≠ ink row.colors y := by
    intro x hx y hy _ e
    have hx' : x ∈ candidates row.palette := List.mem_toFinset.mp hx
    have hy' : y ∈ candidates row.palette := List.mem_toFinset.mp hy
    have outer := List.all_eq_true.mp accepted x hx'
    have pair := List.all_eq_true.mp outer y hy'
    simpa [e] using pair
  have color := Erdos132.LiftCliqueCertificate.color_leaf (edge row.palette)
    (fun _ => True) ∅ L 17 16 (by decide) (ink row.colors) proper
  have agreement : Erdos132.LiftCliqueCertificate.Compatible (edge row.palette) rem := by
    intro x hx y hy ne
    exact compatible x (smallSet hx) y (smallSet hy) ne
  have cap := color rem subset agreement trivial
  have one' : (1 : Site) ∈ s.erase 0 := Finset.mem_erase.mpr ⟨by decide,one⟩
  change ((s.erase 0).erase 1).card < 17 at cap
  rw [Finset.card_erase_of_mem one',Finset.card_erase_of_mem zero] at cap
  omega

/-- The five possible slots in each of the four norms are compile-time
palette bits. Only the anchor code 1 is allowed in the first norm. -/
def choices (h size : ℕ) : List ℕ :=
  ((List.range 32).filter fun m =>
    ((List.range 5).filter fun i => m.testBit i).length == size).map fun m =>
      (List.range 5).foldl (fun acc i => if m.testBit i then acc+2^(h+5*i) else acc) 0

def portfolios (second third : ℕ) : List ℕ :=
  (choices 2 second).flatMap fun b =>
    (choices 3 third).flatMap fun c =>
      (choices 4 1).map fun d => 2+b+c+d

#print axioms card_of_checked
end Erdos132.FiveAdicRingCertificate
