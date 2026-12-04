import W19NestFirstClocks
import W19NestFirstGeometry

/-!
Exact projections of the S(0) word onto its three owners. The auxiliary
indexed-list identities split a physical word at the unique shared seam,
including zero-length prefixes or suffixes.
-/

namespace W19NestFirstTrace

open W19ClockTraps W19EventModel W19NestFirstClocks W19NestFirstGeometry

private theorem bc_traces (xs : List (ℕ × ℕ)) :
    ownerTrace .a (bcBlock xs) = [] ∧
    ownerTrace .b (bcBlock xs) = xs.map (fun v => ev .b false true v.1) ∧
    ownerTrace .c (bcBlock xs) = xs.map (fun v => ev .c false true v.2) := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v xs ih =>
    rcases v with ⟨b,c⟩
    exact ⟨ih.1, congrArg (ev .b false true b :: ·) ih.2.1,
      congrArg (ev .c false true c :: ·) ih.2.2⟩

private theorem ac_traces (xs : List (ℕ × ℕ)) :
    ownerTrace .a (acBlock xs) = xs.map (fun v => ev .a false true v.1) ∧
    ownerTrace .b (acBlock xs) = [] ∧
    ownerTrace .c (acBlock xs) = xs.map (fun v => ev .c true false v.2) := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v xs ih =>
    rcases v with ⟨a,c⟩
    exact ⟨congrArg (ev .a false true a :: ·) ih.1, ih.2.1,
      congrArg (ev .c true false c :: ·) ih.2.2⟩

private theorem ab_traces (xs : List (ℕ × ℕ)) :
    ownerTrace .a (abBlock xs) = xs.map (fun v => ev .a true false v.2) ∧
    ownerTrace .b (abBlock xs) = xs.map (fun v => ev .b true false v.1) ∧
    ownerTrace .c (abBlock xs) = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v xs ih =>
    rcases v with ⟨b,a⟩
    exact ⟨congrArg (ev .a true false a :: ·) ih.1,
      congrArg (ev .b true false b :: ·) ih.2.1, ih.2.2⟩

private theorem trace_append (o : Owner) (u v : List Event) :
    ownerTrace o (u ++ v) = ownerTrace o u ++ ownerTrace o v :=
  List.filter_append u v

private theorem trace_cons (o : Owner) (e : Event) (v : List Event) :
    ownerTrace o (e :: v) = if e.move.owner == o then e :: ownerTrace o v else ownerTrace o v :=
  List.filter_cons

theorem word_traces (bc ac ab : List (ℕ × ℕ)) (b c d finalA : ℕ) :
    let w := word bc ac ab b c d finalA
    (ownerTrace .a w = ev .a true true 0 ::
      ((ac.map (fun v => ev .a false true v.1)) ++ [ev .a true true finalA] ++
       ab.map (fun v => ev .a true false v.2))) ∧
    (ownerTrace .b w = (bc.map (fun v => ev .b false true v.1)) ++
       [ev .b false true b, ev .b true true d] ++ ab.map (fun v => ev .b true false v.1)) ∧
    (ownerTrace .c w = (bc.map (fun v => ev .c false true v.2)) ++
       [ev .c true true c] ++ ac.map (fun v => ev .c true false v.2)) := by
  obtain ⟨ba,bb,bc'⟩ := bc_traces bc
  obtain ⟨aa,ab',ac'⟩ := ac_traces ac
  obtain ⟨xa,xb,xc⟩ := ab_traces ab
  simp only [word, trace_cons, trace_append, ba,bb,bc',aa,ab',ac',xa,xb,xc]
  simp [bcHandoff, ev, ownerTrace, List.append_assoc]

variable {α : Type*} {m n : ℕ}

def before (L : Fin (m+n+1) → α) (i : Fin m) : α := L (leftLeaf n i.castSucc)
def middle (L : Fin (m+n+1) → α) : α := L (rightLeaf m 0)
def after (L : Fin (m+n+1) → α) (i : Fin n) : α := L (rightLeaf m i.succ)

theorem ofFn_seam (L : Fin (m+n+1) → α) :
    List.ofFn L = List.ofFn (before (m:=m) (n:=n) L) ++ [middle (m:=m) (n:=n) L] ++ List.ofFn (after (m:=m) (n:=n) L) := by
  have h := @List.ofFn_add α m (n+1) L
  rw [List.ofFn_succ (f := fun i : Fin (n+1) => L (i.natAdd m))] at h
  have hbefore : (fun i : Fin m => L (i.castLE (Nat.le_add_right m (n+1)))) =
      before (m:=m) (n:=n) L := by
    funext i
    exact congrArg L (Fin.ext rfl)
  have hmiddle : L ((0 : Fin (n+1)).natAdd m) = middle (m:=m) (n:=n) L :=
    congrArg L (Fin.ext rfl)
  have hafter : (fun i : Fin n => L (i.succ.natAdd m)) = after (m:=m) (n:=n) L := by
    funext i
    exact congrArg L (Fin.ext rfl)
  rw [hbefore, hmiddle, hafter] at h
  simpa only [List.append_assoc, List.singleton_append] using h

theorem ofFn_initial (L : Fin ((m+1)+n+1) → α) :
    List.ofFn L = before (m:=m+1) (n:=n) L 0 ::
      (List.ofFn (fun i : Fin m => before (m:=m+1) (n:=n) L i.succ) ++ [middle (m:=m+1) (n:=n) L] ++ List.ofFn (after (m:=m+1) (n:=n) L)) := by
  rw [ofFn_seam L, List.ofFn_succ (f := before (m:=m+1) (n:=n) L)]
  rfl

theorem ofFn_penultimate (L : Fin ((m+1)+n+1) → α) :
    List.ofFn L =
      List.ofFn (fun i : Fin m => before (m:=m+1) (n:=n) L i.castSucc) ++
        [before (m:=m+1) (n:=n) L (Fin.last m), middle (m:=m+1) (n:=n) L] ++ List.ofFn (after (m:=m+1) (n:=n) L) := by
  rw [ofFn_seam L, List.ofFn_succ_last (f := before (m:=m+1) (n:=n) L)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end W19NestFirstTrace
