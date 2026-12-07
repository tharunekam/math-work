import Init
import Init.Data.List.Sublist
import Init.Data.List.Lemmas
import Init.Omega

namespace Erdos132.PrimeElevenClique

abbrev Site := Nat × Nat

def compatible (bank : Nat) (x y : Site) : Bool :=
  let u := (x.1 + 11 - y.1) % 11
  let v := (x.2 + 11 - y.2) % 11
  let h := (u*v)%11
  h != 0 && bank.testBit (h-1)

def offLine (x : Site) : Bool := x.1 != x.2

def candidates (bank : Nat) : List Site :=
  ((List.range 9).flatMap fun x => (List.range 9).map fun y => (x+2,y+2)).filter
    (fun z => compatible bank z (0,0) && compatible bank z (1,1))

def scan (needed : Nat) (f : Site → List Site → Bool) : List Site → Bool
  | [] => true
  | a :: l => if l.length < needed then true else f a l && scan needed f l

def clique (bank : Nat) (full : Bool) : Nat → Bool → List Site → Bool
  | 0, dirty, _ => full && !dirty
  | k+1, dirty, sites =>
    scan k (fun p rest => clique bank full k (dirty || offLine p)
      (rest.filter (compatible bank p))) sites

def hueCount (b : Nat) : Nat := ((List.range 10).filter (b.testBit ·)).length

def target : Nat → Nat
  | 1 => 3
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | _ => 11

def accepted (b : Nat) : Bool :=
  let k := hueCount b
  if b.testBit 0 && k ≤ 5 then clique b (k==5) (target k-2) false (candidates b) else true

def page (start count : Nat) : Bool := (List.range count).all fun i => accepted (start+i)

private theorem scan_sound {need : Nat} {f : Site → List Site → Bool} {p : Site}
    (r : List Site) (sr : need ≤ r.length) (sites : List Site)
    (valid : scan need f sites = true) (hs : (p::r).Sublist sites) :
    ∃ tail, r.Sublist tail ∧ f p tail = true := by
  induction sites with
  | nil => cases hs
  | cons a sites ih =>
    have allSize := hs.length_le
    simp only [List.length_cons] at allSize
    have enough : ¬ sites.length < need := by omega
    have checks : f a sites = true ∧ scan need f sites = true := by
      simpa [scan,enough] using valid
    cases hs with
    | cons _ sub => exact ih checks.2 sub
    | cons_cons _ sub => exact ⟨sites,sub,checks.1⟩

/-- Every ordered compatible sublist of the tested size is enumerated. -/
theorem clique_sound (bank : Nat) (full : Bool) (n : Nat) :
    ∀ (dirty : Bool) (sites picked : List Site), picked.length=n →
      picked.Sublist sites →
      picked.Pairwise (fun x y => compatible bank x y = true) →
      clique bank full n dirty sites = true →
      full = true ∧ dirty = false ∧ ∀ p ∈ picked, offLine p = false := by
  induction n with
  | zero =>
    intro dirty sites picked len sub pw ok
    have h := List.length_eq_zero_iff.mp len
    subst picked
    cases full <;> cases dirty <;> simp_all [clique]
  | succ k ih =>
    intro dirty sites picked len sub pw ok
    cases picked with
    | nil => simp at len
    | cons p r =>
      have rl : r.length = k := by simpa using len
      obtain ⟨tail,subset,valid⟩ := scan_sound r (Nat.le_of_eq rl.symm) sites ok sub
      have head := (List.pairwise_cons.mp pw).1
      have filter : r.filter (compatible bank p) = r := List.filter_eq_self.mpr head
      have sr : r.Sublist (tail.filter (compatible bank p)) := by
        simpa only [filter] using subset.filter (compatible bank p)
      obtain ⟨f,b,good⟩ := ih (dirty || offLine p) (tail.filter (compatible bank p)) r rl sr
        (List.pairwise_cons.mp pw).2 valid
      have bh : dirty = false ∧ offLine p = false := by simpa using b
      refine ⟨f,bh.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with eq | hr
      · subst x
        exact bh.2
      · exact good x hr

#print axioms clique_sound
end Erdos132.PrimeElevenClique
