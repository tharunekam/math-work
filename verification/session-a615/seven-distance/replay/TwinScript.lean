import TwinSwap

/-! A compact proof tree for the twin-tree starts. The checker validates
every proposed deduction and covers each remaining new incidence.
Session sess-20261210-0059-a615. -/
namespace Cage70.TwinSearch
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search Finset

inductive Task where
  | solve (q : Data)
  | choose (g : Table) (s : Bool) (x : V) (left : ℕ)

def Task.feasible : Task → Prop
  | .solve q => ∃ R, Fits R q
  | .choose g s x left => extend g s x left

inductive Tree where
  | close (s : Bool) (x : V)
  | clique (s : Bool) (b : ℕ)
  | cut (s : Bool) (x y : V) (tail : Tree)
  | force (s : Bool) (x y : V) (tail : Tree)
  | fork (s : Bool) (x : V) (choices : Tree)
  | take (y z : V) (child rest : Tree)
  | done

def Tree.check : Tree → Task → Bool
  | .close s x, .solve q => shortage q s x
  | .clique s b, .solve q => five q s b
  | .cut s x y tail, .solve q => tail.check (.solve (prune q s x y))
  | .force s x y tail, .solve q =>
    forced q s x y && tail.check (.solve (init (q.g.addI s x y)))
  | .fork s x choices, .solve q =>
    (!q.g.full s x) && choices.check (.choose q.g s x (remain q s x))
  | .take y z child rest, .choose g s x left =>
    child.check (.solve (init (g.addI s x y))) &&
      rest.check (.choose g s x (bitDiff left (exclude g s y z)))
  | .done, .choose _ _ _ left => left == 0
  | _,_ => false

theorem Tree.reject (t : Tree) {task : Task} (good : t.check task = true)
    (h : task.feasible) : False := by
  induction t generalizing task with
  | close s x =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      exact hq.enough (s := s) (x := x) good
    | choose => simp [Tree.check] at good
  | clique s b =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      exact hq.no_five (s := s) (b := b) good
    | choose => simp [Tree.check] at good
  | cut s x y tail ih =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      exact ih (task := .solve (prune q s x y)) good ⟨R,hq.prune_ok s x y⟩
    | choose => simp [Tree.check] at good
  | force s x y tail ih =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      rw [Tree.check,Bool.and_eq_true] at good
      exact ih good.2 ⟨R,(hq.addI (hq.must good.1)).reset⟩
    | choose => simp [Tree.check] at good
  | fork s x choices ih =>
    cases task with
    | solve q =>
      obtain ⟨R,hq⟩ := h
      rw [Tree.check,Bool.and_eq_true] at good
      have short : q.g.full s x = false := by simpa using good.1
      exact ih good.2 (hq.choose short)
    | choose => simp [Tree.check] at good
  | take y z child rest ih jh =>
    cases task with
    | solve => simp [Tree.check] at good
    | choose g s x left =>
      rw [Tree.check,Bool.and_eq_true] at good
      exact jh good.2 (reduce y z h (ih good.1))
  | done =>
    cases task with
    | solve => simp [Tree.check] at good
    | choose g s x left =>
      obtain ⟨y,hit,_⟩ := h
      have eq : left = 0 := by simpa [Tree.check] using good
      simp [eq] at hit

def decode : ℕ → Bool → ℕ → Tree
  | 0, _, _ => .done
  | d+1, mode, n =>
    if mode then
      if n = 0 then .done else
      let pair := n.testBit 0
      let off := if pair then 13 else 8
      let key := (n >>> 2) % (if pair then 2048 else 64) - 1
      let y := Fin.ofNat 35 (if pair then key / 35 else key)
      let z := Fin.ofNat 35 key
      let tail := n >>> off
      if n.testBit 1 then
        let width := tail % 131072
        .take y z (decode d false ((tail >>> 17) % (1 <<< width)))
          (decode d true (tail >>> (17 + width)))
      else .take y z (decode d false tail) .done
    else
      let v := n >>> 2
      let k := v % 4096
      let x := Fin.ofNat 35 (k / 35)
      let y := Fin.ofNat 35 k
      let s := decide (1225 ≤ k)
      match n % 4 with
      | 0 => if v < 70 then .close (decide (35 ≤ v)) (Fin.ofNat 35 v)
             else .clique (v.testBit 0) (v >>> 1)
      | 1 => .cut s x y (decode d false (n >>> 14))
      | 2 => .force s x y (decode d false (n >>> 14))
      | _ =>
        let p := v % 128
        .fork (decide (35 ≤ p)) (Fin.ofNat 35 p) (decode d true (n >>> 9))

def accepts (u : ℕ × ℕ) (d n : ℕ) : Bool :=
  (decode d false n).check (.solve (init ⟨u.1,u.2⟩))

def closed (u : ℕ × ℕ) : Prop := ∀ R, Fits R (init ⟨u.1,u.2⟩) → False

theorem accept_sound {u : ℕ × ℕ} {d n : ℕ} (h : accepts u d n = true) : closed u :=
  fun R f => (decode d false n).reject (task := .solve (init ⟨u.1,u.2⟩)) h ⟨R,f⟩

end Cage70.TwinSearch
#print axioms Cage70.TwinSearch.Tree.reject
#print axioms Cage70.TwinSearch.accept_sound
