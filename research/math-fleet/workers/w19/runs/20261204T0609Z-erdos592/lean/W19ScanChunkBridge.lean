import W19PrunedGeometry
import W19FirstRunSemantics

/-!
The physical maximum scan at a retained run-head is the maximum of the
previous retained run's unmarked tail and this head's incoming height.
The two initial owner-runs may put their dummy mark anywhere: no head
mark hypothesis is imposed there. Their contribution and the first
retained output are discarded before deriving the nine constraints.
-/

namespace W19ScanChunkBridge

open W19PrunedGeometry W19FirstRunSemantics
open W19FreedomProgram

def plain (xs : List (Fin 4)) : List (ℕ × Bool) := xs.map (fun x => (x.val+1,false))

def body (q : Chunk) : List (ℕ × Bool) := (q.head.val+1,true)::plain q.tail

private def mx : List (Fin 4) → ℕ
  | [] => 0
  | x::xs => max (x.val+1) (mx xs)

private theorem folded (xs : List (Fin 4)) (x : Fin 4) :
    (xs.foldl max x).val+1=max (x.val+1) (mx xs) := by
  induction xs generalizing x with
  | nil => simp [mx]
  | cons y ys ih =>
    rw [List.foldl_cons,ih,mx,Fin.coe_max,← Nat.add_max_add_right,max_assoc]

private theorem max_exact (xs : List (Fin 4)) : (tailHeight xs).val=mx xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact folded xs x

theorem scan_plain (carry : ℕ) (xs : List (Fin 4)) :
    scan carry (plain xs)=([],max carry (tailHeight xs).val) := by
  rw [max_exact]
  induction xs generalizing carry with
  | nil => simp [plain,scan,mx]
  | cons x xs ih =>
    change scan (max carry (x.val+1)) (plain xs) = _
    rw [ih,mx,max_assoc]

theorem scan_body (carry : ℕ) (q : Chunk) :
    scan carry (body q)=([max carry (q.head.val+1)],(tailHeight q.tail).val) := by
  simp [body,scan,scan_plain]

def outputs : ℕ → List Chunk → List ℕ
  | _,[] => []
  | c,q::qs => max c (q.head.val+1) :: outputs (tailHeight q.tail).val qs

theorem scan_bodies (carry : ℕ) (qs : List Chunk) :
    (scan carry (qs.flatMap body)).1=outputs carry qs := by
  induction qs generalizing carry with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons,scan_append,scan_body,ih,outputs,List.singleton_append]

def leftRuns (q : Fin 13 → Chunk) : List Chunk := [q 2,q 4,q 6,q 8,q 10,q 12]
def rightRuns (q : Fin 13 → Chunk) : List Chunk := [q 3,q 5,q 7,q 9,q 11]

/-- Only the full scanned output and the number of retained runs are
needed. It is unnecessary to assume that the initial dummy lies at the
head of the first physical run. -/
private theorem discard_two (old : List ℕ) (x a b : ℕ) (xs ys : List ℕ)
    (hlen : xs.length=ys.length) (h : old++(x::xs)=a::b::ys) : xs=ys := by
  have hn := congrArg List.length h
  simp only [List.length_append,List.length_cons] at hn
  have hold : old.length=1 := by omega
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp hold
  exact (List.cons.inj (List.cons.inj h).2).2

theorem nine_of_scans (q : Fin 13 → Chunk) (da db : List (ℕ × Bool))
    (ha : (scan 0 (da++(leftRuns q).flatMap body)).1=[4,4,2,3,4,3,2])
    (hb : (scan 0 (db++(rightRuns q).flatMap body)).1=[4,4,1,1,1,1]) : Nine q := by
  simp only [scan_append,scan_bodies,leftRuns,rightRuns,outputs] at ha hb
  have hx := discard_two _ _ _ _ _ _ (by rfl) ha
  have hy := discard_two _ _ _ _ _ _ (by rfl) hb
  simp only [List.cons.injEq,and_true] at hx hy
  exact ⟨hx.1,hy.1,hx.2.1,hy.2.1,hx.2.2.1,hy.2.2.1,hx.2.2.2.1,hy.2.2.2,hx.2.2.2.2⟩

def codedBody (q : Chunk) : List (Fin 4 × Bool) :=
  (q.head,true)::q.tail.map (fun v => (v,false))

def decode (xs : List (Fin 4 × Bool)) : List (ℕ × Bool) := xs.map (fun z => (z.1.val+1,z.2))

theorem coded_levels (q : Chunk) : (codedBody q).map Prod.fst=q.head::q.tail := by
  simp [codedBody,List.map_map,Function.comp_def]

theorem decode_bodies (qs : List Chunk) : decode (qs.flatMap codedBody)=qs.flatMap body := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons,decode,List.map_append] at *
    rw [ih]
    simp [codedBody,body,plain,List.map_map,Function.comp_def]

theorem decode_tagged (gs : List ℕ) (flags : List Bool)
    (hb : ∀ g ∈ gs, 1≤g ∧ g≤4) : decode ((gs.map code).zip flags)=gs.zip flags := by
  induction gs generalizing flags with
  | nil => simp [decode]
  | cons x xs ih =>
    cases flags with
    | nil => simp [decode]
    | cons b bs =>
      have h := hb x (.head _)
      have ht := ih bs (fun g hg => hb g (.tail _ hg))
      simp only [List.map_cons,List.zip_cons_cons,decode] at ht ⊢
      simp only [decode_code h.1 h.2,ht]

theorem nine_of_tagged (q : Fin 13 → Chunk) (ga gb : List ℕ) (ta tb : List Token)
    (da db : List (Fin 4 × Bool))
    (hga : ∀ g ∈ ga, 1≤g ∧ g≤4) (hgb : ∀ g ∈ gb, 1≤g ∧ g≤4)
    (pa : (ga.map code).zip (ta.map Prod.snd)=da++(leftRuns q).flatMap codedBody)
    (pb : (gb.map code).zip (tb.map Prod.snd)=db++(rightRuns q).flatMap codedBody)
    (ha : (scan 0 (tagged ga ta)).1=[4,4,2,3,4,3,2])
    (hb : (scan 0 (tagged gb tb)).1=[4,4,1,1,1,1]) : Nine q := by
  have conv (gs : List ℕ) (flags : List Bool) (d : List (Fin 4 × Bool)) (qs : List Chunk)
      (hh : ∀ g ∈ gs,1≤g ∧ g≤4) (hp : (gs.map code).zip flags=d++qs.flatMap codedBody) :
      gs.zip flags=decode d++qs.flatMap body := by
    calc
      _ = decode ((gs.map code).zip flags) := (decode_tagged gs flags hh).symm
      _ = decode d++decode (qs.flatMap codedBody) := by rw [hp]; exact List.map_append
      _ = _ := by rw [decode_bodies]
  apply nine_of_scans q (decode da) (decode db)
  · simpa only [tagged,conv ga _ da _ hga pa] using ha
  · simpa only [tagged,conv gb _ db _ hgb pb] using hb

end W19ScanChunkBridge
