import GroupClause

namespace W40PageCheck
open W40PackedBoard

abbrev Page := List (List Lit)
abbrev Pages := Nat → Page

/-- The low width bits choose the next page. Every selected page can be reused. -/
def run (p : Pages) (mask width : Nat) : Nat → Nat → Board → Board
  | 0, _, state => state
  | n+1, codes, state =>
    run p mask width n (codes >>> width) (sweep (p (codes % (2^width))) mask state)

theorem run_good {v : Nat → Bool} {row mask : Nat} {p : Pages}
    (hp : ∀ i c, c ∈ p i → modelsClause v c) (width n codes : Nat)
    (s : Board) (hg : Good v row s) : Good v row (run p mask width n codes s) := by
  induction n generalizing s codes with
  | zero => exact hg
  | succ n ih => exact ih _ _ (sweep_good _ _ hg (hp _))

def finish (p : Pages) (mask width n codes : Nat) (s : Board) : Bool :=
  (conflicts (run p mask width n codes s) 1040 &&& mask) == mask

theorem step {p : Pages} {mask width n codes : Nat} {s t : Board}
    (equal : sweep (p (codes % (2^width))) mask s = t)
    (tail : finish p mask width n (codes >>> width) t = true) :
    finish p mask width (n+1) codes s = true := by
  simpa only [finish, run, equal] using tail

def check (p : Pages) (tree : Tree) (width n codes : Nat) : Bool :=
  finish p (2^tree.count-1) width n codes (seed tree 1040)

theorem beginState {p : Pages} {tree : Tree} {width n codes : Nat} {s : Board}
    (h : seed tree 1040 = s) (tail : finish p (2^tree.count-1) width n codes s = true) :
    check p tree width n codes = true := by simpa only [check,h] using tail

theorem sound {p : Pages} {t : Tree} {width n codes : Nat}
    (ok : check p t width n codes = true) (v : Nat → Bool)
    (hp : ∀ i c, c ∈ p i → modelsClause v c) : False := by
  let u := 2^t.count-1
  let s := run p u width n codes (seed t 1040)
  have hg : Good v (t.row v) s := run_good hp width n codes _ (seed_good t 1040 v)
  have hc := conflicts_clear hg 1040
  have hu : u.testBit (t.row v) = true := by simpa [u] using t.row_lt v
  have hb : conflicts s 1040 &&& u = u := by simpa only [check,finish,s,u,beq_iff_eq] using ok
  have h := congrArg (fun mask : Nat => mask.testBit (t.row v)) hb
  simp [Nat.testBit_and, hc,hu] at h

def lookup (pages : List Page) (i : Nat) : Page := pages[i]?.getD []

theorem models_lookup {v : Nat → Bool} {ps : List Page}
    (h : ∀ c ∈ ps.flatten, modelsClause v c) (i : Nat) (c : List Lit)
    (hc : c ∈ lookup ps i) : modelsClause v c := by
  unfold lookup at hc
  cases he : ps[i]? with
  | none => simp [he] at hc
  | some page =>
    apply h
    apply List.mem_flatten.mpr
    exact ⟨page, List.mem_of_getElem? he, by simpa [he] using hc⟩

end W40PageCheck
#print axioms W40PageCheck.sound
