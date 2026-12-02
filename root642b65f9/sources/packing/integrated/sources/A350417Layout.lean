module

public import A350417EventTrace

@[expose] public section

namespace A350417.Event
namespace Layout

/-- A split chooses the horizontal order of two squares whose vertical spans intersect.
A leaf lists one directed chain in the current branch. -/
inductive ProofTree where
  | split (a b : Nat) (left right : ProofTree)
  | leaf (a : Nat) (rest : List Nat)

structure Template where
  width : Nat
  meetings : List (Nat × Nat)
  tree : ProofTree

def linked (before : List (Nat × Nat)) (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => before.contains (a,b) && linked before b bs

def checkTree (n : Nat) (meetings before : List (Nat × Nat)) : ProofTree → Bool
  | .leaf a bs =>
    decide (n < a + bs.sum) && (a :: bs).all (· ≤ n) && linked before a bs
  | .split a b left right =>
    (meetings.contains (a,b) || meetings.contains (b,a)) &&
    checkTree n meetings ((a,b)::before) left && checkTree n meetings ((b,a)::before) right

/-- Detect vertical intersection strictly below the target, with each side
present in its reported batch. This test also rejects a purported self-pair. -/
def meeting (H : Nat) (trace : List Batch) (a b : Nat) : Bool :=
  decide (a ≠ b) && trace.any fun u =>
    decide (a ∈ u.sides) && trace.any fun v =>
      decide (b ∈ v.sides) &&
      decide (max u.time v.time < min H (min (u.time+a) (v.time+b)))

def applies (n H : Nat) (trace : List Batch) (c : Template) : Bool :=
  decide (n ≤ c.width) && c.meetings.all fun ab => meeting H trace ab.1 ab.2

private theorem linked_bound {n : Nat} {x : Nat → Nat} {before : List (Nat × Nat)}
    (bx : ∀ s ≤ n, x s+s ≤ n)
    (be : ∀ ab ∈ before, x ab.1+ab.1 ≤ x ab.2)
    (a : Nat) (bs : List Nat) (small : ∀ s ∈ a::bs, s ≤ n)
    (h : linked before a bs = true) : x a+a+bs.sum ≤ n := by
  induction bs generalizing a with
  | nil => simpa using bx a (small a (by simp))
  | cons b bs ih =>
    simp only [linked,Bool.and_eq_true] at h
    obtain ⟨hab,hrest⟩ := h
    have hrel := be (a,b) (List.contains_iff_mem.mp hab)
    have tail := ih b (fun k hk => small k (List.mem_cons_of_mem _ hk)) hrest
    simp only [List.sum_cons]
    change x a+a ≤ x b at hrel
    omega

private theorem checkTree_sound {n : Nat} {x : Nat → Nat} {meetings : List (Nat × Nat)}
    (bx : ∀ s ≤ n, x s+s ≤ n)
    (hm : ∀ ab ∈ meetings, x ab.1+ab.1 ≤ x ab.2 ∨ x ab.2+ab.2 ≤ x ab.1)
    (tree : ProofTree) (before : List (Nat × Nat))
    (be : ∀ ab ∈ before, x ab.1+ab.1 ≤ x ab.2)
    (h : checkTree n meetings before tree = true) : False := by
  induction tree generalizing before with
  | leaf a rest =>
    simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    have bound := linked_bound bx be a rest h.1.2 h.2
    omega
  | split a b l r ihl ihr =>
    simp only [checkTree,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at h
    have directions : x a+a ≤ x b ∨ x b+b ≤ x a := by
      rcases h.1.1 with hab | hba
      · exact hm (a,b) hab
      · exact (hm (b,a) hba).symm
    rcases directions with hab | hba
    · apply ihl ((a,b)::before) _ h.1.2
      intro e he
      obtain rfl | he := List.mem_cons.mp he
      · exact hab
      · exact be _ he
    · apply ihr ((b,a)::before) _ h.2
      intro e he
      obtain rfl | he := List.mem_cons.mp he
      · exact hba
      · exact be _ he

private theorem horizontal_order {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    {p q : Tile} (hp : p ∈ tiles) (hq : q ∈ tiles) (hne : p.s ≠ q.s) {j : Nat}
    (hy : p.y ≤ j ∧ j < p.y+p.s) (hz : q.y ≤ j ∧ j < q.y+q.s) :
    p.x+p.s ≤ q.x ∨ q.x+q.s ≤ p.x := by
  by_contra! bad
  have ps := (G.bounds p hp).1
  have qs := (G.bounds q hq).1
  apply G.disjoint p hp q hq hne (max p.x q.x) j
  · exact ⟨le_max_left _ _, max_lt (by omega) bad.1,hy⟩
  · exact ⟨le_max_right _ _,max_lt bad.2 (by omega),hz⟩

private noncomputable def origin (tiles : List Tile) (s : Nat) : Nat :=
  if h : ∃ p ∈ tiles, p.s=s then (Classical.choose h).x else 0

private theorem origin_of_mem {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    {p : Tile} (hp : p ∈ tiles) : origin tiles p.s = p.x := by
  classical
  have h : ∃ q ∈ tiles, q.s=p.s := ⟨p,hp,rfl⟩
  rw [origin,dif_pos h]
  have he := List.inj_on_of_nodup_map G.sizes (Classical.choose_spec h).1 hp
    (Classical.choose_spec h).2
  rw [he]

private theorem origin_bound {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    {W : Nat} (hn : n ≤ W) (s : Nat) (hs : s ≤ W) : origin tiles s+s ≤ W := by
  classical
  by_cases h : ∃ p ∈ tiles, p.s=s
  · obtain ⟨p,hp,rfl⟩ := h
    rw [origin_of_mem G hp]
    exact le_trans (G.bounds p hp).2.2.1 hn
  · simpa [origin,h] using hs

private theorem meeting_sound {n H : Nat} {tiles : List Tile} (G : GridPacking n H tiles)
    {trace : List Batch} (hr : Realizes tiles trace) (a b : Nat) (h : meeting H trace a b = true) :
    origin tiles a+a ≤ origin tiles b ∨ origin tiles b+b ≤ origin tiles a := by
  simp only [meeting,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨hab,u,hu,hua,v,hv,hvb,hlt⟩ := h
  obtain ⟨p,hp,hy,hs⟩ := (hr u.time a).mp ⟨u,hu,rfl,hua⟩
  obtain ⟨q,hq,hz,ht⟩ := (hr v.time b).mp ⟨v,hv,rfl,hvb⟩
  subst a; subst b
  rw [origin_of_mem G hp,origin_of_mem G hq]
  apply horizontal_order G hp hq hab (j := max u.time v.time)
  · omega
  · omega

theorem template_sound {n H : Nat} {tiles : List Tile} {trace : List Batch} (c : Template)
    (ok : checkTree c.width c.meetings [] c.tree = true)
    (matchTrace : applies n H trace c = true) (G : GridPacking n H tiles) (hr : Realizes tiles trace) :
    False := by
  simp only [applies,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at matchTrace
  exact checkTree_sound (origin_bound G matchTrace.1)
    (fun ab hab => meeting_sound G hr ab.1 ab.2 (matchTrace.2 ab hab))
    c.tree [] (by simp) ok


set_option maxRecDepth 20000
set_option maxHeartbeats 0

def template0 : Template :=
  ⟨58,[(10,13),(10,16),(10,21),(13,21),(13,24),(14,20),(14,24),(16,21),(16,33),(20,24),(20,32),(21,24)],
    (.split 32 20 (.split 20 24 (.leaf 32 [20,24]) (.split 24 21 (.split 14 24 (.leaf 14 [24,21]) (.split 20 14 (.leaf 32 [20,14]) (.split 24 13 (.split 21 16 (.leaf 24 [21,16]) (.split 16 33 (.split 10 16 (.leaf 10 [16,33]) (.split 13 21 (.split 10 21 (.split 13 10 (.leaf 24 [13,10,21]) (.leaf 16 [10,13,21])) (.leaf 24 [13,21,10])) (.split 10 21 (.leaf 16 [10,21,13]) (.split 13 10 (.leaf 16 [21,13,10]) (.leaf 16 [21,10,13]))))) (.leaf 33 [16,21]))) (.leaf 13 [24,14,20])))) (.leaf 21 [24,20]))) (.split 20 24 (.split 24 21 (.leaf 20 [24,21]) (.split 14 24 (.split 20 14 (.split 24 13 (.leaf 20 [14,24,13]) (.split 21 16 (.split 16 33 (.leaf 21 [16,33]) (.split 10 16 (.split 13 21 (.split 10 21 (.split 13 10 (.leaf 13 [10,21,16]) (.leaf 10 [13,21,16])) (.leaf 13 [21,10,16])) (.split 10 21 (.leaf 10 [21,13,24]) (.split 13 10 (.leaf 21 [13,10,16]) (.leaf 21 [10,13,24])))) (.leaf 33 [16,10]))) (.leaf 16 [21,24]))) (.leaf 14 [20,32])) (.leaf 21 [24,14]))) (.leaf 24 [20,32])))⟩

def template1 : Template :=
  ⟨60,[(10,20),(10,21),(10,28),(19,20),(19,21),(19,33),(20,21),(21,28),(28,32)],
    (.split 32 28 (.split 28 21 (.leaf 32 [28,21]) (.split 21 20 (.split 21 19 (.split 19 33 (.leaf 21 [19,33]) (.split 20 19 (.split 28 10 (.leaf 32 [28,10]) (.split 10 21 (.leaf 10 [21,20,19]) (.split 10 20 (.leaf 21 [10,20,19]) (.leaf 21 [20,10,28])))) (.leaf 33 [19,20]))) (.leaf 19 [21,28])) (.leaf 20 [21,28]))) (.split 28 21 (.split 21 20 (.leaf 28 [21,20]) (.split 21 19 (.leaf 28 [21,19]) (.split 19 33 (.split 20 19 (.leaf 20 [19,33]) (.split 28 10 (.split 10 21 (.split 10 20 (.leaf 28 [10,20,21]) (.leaf 19 [20,10,21])) (.leaf 19 [20,21,10])) (.leaf 10 [28,32]))) (.leaf 33 [19,21])))) (.leaf 21 [28,32])))⟩

def template2 : Template :=
  ⟨60,[(13,17),(13,23),(13,24),(16,21),(16,23),(17,19),(17,24),(19,24),(19,33),(21,23),(23,24)],
    (.split 19 33 (.split 24 19 (.leaf 24 [19,33]) (.split 23 24 (.split 21 23 (.leaf 21 [23,24]) (.split 24 17 (.leaf 23 [24,17]) (.split 17 19 (.leaf 17 [19,33]) (.split 16 23 (.leaf 16 [23,24]) (.split 13 24 (.split 13 17 (.split 23 13 (.leaf 23 [13,17,24]) (.split 21 16 (.leaf 13 [23,21,16]) (.leaf 13 [23,16,21]))) (.leaf 19 [17,13,24])) (.leaf 19 [17,24,13])))))) (.leaf 19 [24,23]))) (.split 24 19 (.split 23 24 (.leaf 23 [24,19]) (.split 21 23 (.split 24 17 (.split 17 19 (.split 16 23 (.split 13 24 (.leaf 13 [24,17,19]) (.split 13 17 (.leaf 24 [13,17,19]) (.split 23 13 (.split 21 16 (.leaf 21 [16,23,13]) (.leaf 16 [21,23,13])) (.leaf 24 [17,13,23])))) (.leaf 24 [23,16])) (.leaf 33 [19,17])) (.leaf 17 [24,23])) (.leaf 24 [23,21]))) (.leaf 33 [19,24])))⟩

def template3 : Template :=
  ⟨49,[(9,13),(9,19),(9,21),(12,16),(12,19),(13,15),(13,21),(15,21),(15,26),(16,19),(19,21)],
    (.split 15 26 (.split 21 15 (.leaf 21 [15,26]) (.split 19 21 (.split 16 19 (.leaf 16 [19,21]) (.split 13 21 (.split 13 15 (.leaf 13 [15,26]) (.split 12 19 (.leaf 12 [19,21]) (.split 9 21 (.split 9 13 (.split 19 9 (.leaf 19 [9,13,21]) (.split 12 16 (.leaf 9 [19,12,16]) (.leaf 9 [19,16,12]))) (.leaf 15 [13,9,21])) (.leaf 15 [13,21,9])))) (.leaf 19 [21,13]))) (.leaf 15 [21,19]))) (.split 21 15 (.split 19 21 (.leaf 19 [21,15]) (.split 16 19 (.split 13 21 (.leaf 13 [21,19]) (.split 13 15 (.split 12 19 (.split 9 21 (.leaf 9 [21,13,15]) (.split 9 13 (.leaf 21 [9,13,15]) (.split 19 9 (.split 12 16 (.leaf 12 [16,19,9]) (.leaf 16 [12,19,9])) (.leaf 21 [13,9,19])))) (.leaf 21 [19,12])) (.leaf 26 [15,13]))) (.leaf 21 [19,16]))) (.leaf 26 [15,21])))⟩

def template4 : Template :=
  ⟨60,[(12,19),(12,21),(12,29),(19,20),(19,21),(19,29),(20,21),(20,27),(29,31)],
    (.split 31 29 (.split 29 19 (.leaf 31 [29,19]) (.split 29 12 (.leaf 31 [29,12]) (.split 19 21 (.split 19 20 (.split 20 27 (.leaf 19 [20,27]) (.split 21 20 (.split 12 19 (.leaf 12 [19,21,20]) (.split 12 21 (.leaf 19 [12,21,20]) (.leaf 21 [12,29]))) (.leaf 27 [20,21]))) (.leaf 20 [19,29])) (.leaf 21 [19,29])))) (.split 29 19 (.split 29 12 (.split 19 21 (.leaf 29 [19,21]) (.split 19 20 (.leaf 29 [19,20]) (.split 20 27 (.split 21 20 (.leaf 21 [20,27]) (.split 12 19 (.split 12 21 (.leaf 29 [12,21]) (.leaf 20 [21,12,19])) (.leaf 20 [21,19,12]))) (.leaf 27 [20,19])))) (.leaf 12 [29,31])) (.leaf 19 [29,31])))⟩

def template5 : Template :=
  ⟨60,[(10,12),(10,17),(10,21),(12,17),(12,21),(14,16),(14,21),(14,25),(16,19),(16,25),(17,21),(19,25),(19,33),(21,25)],
    (.split 19 33 (.split 25 19 (.leaf 25 [19,33]) (.split 21 25 (.split 25 16 (.leaf 21 [25,16]) (.split 16 19 (.leaf 16 [19,33]) (.split 14 25 (.split 14 16 (.split 21 14 (.leaf 21 [14,16,25]) (.split 17 21 (.leaf 17 [21,25]) (.split 17 12 (.leaf 14 [21,17,12]) (.split 12 21 (.split 17 10 (.leaf 14 [21,17,10]) (.split 10 21 (.split 12 10 (.leaf 12 [10,21,25]) (.leaf 10 [12,21,25])) (.leaf 14 [21,10,17]))) (.leaf 14 [21,12,17]))))) (.leaf 19 [16,14,25])) (.leaf 19 [16,25,14])))) (.leaf 19 [25,21]))) (.split 25 19 (.split 21 25 (.leaf 21 [25,19]) (.split 25 16 (.split 16 19 (.split 14 25 (.leaf 14 [25,16,19]) (.split 14 16 (.leaf 25 [14,16,19]) (.split 21 14 (.split 17 21 (.split 17 12 (.split 12 21 (.leaf 17 [12,21,14]) (.split 17 10 (.split 10 21 (.leaf 17 [10,21,14]) (.split 12 10 (.leaf 25 [21,12,10]) (.leaf 25 [21,10,12]))) (.leaf 10 [17,21,14]))) (.leaf 12 [17,21,14])) (.leaf 25 [21,17])) (.leaf 25 [16,14,21])))) (.leaf 33 [19,16])) (.leaf 16 [25,21]))) (.leaf 33 [19,25])))⟩

def template6 : Template :=
  ⟨35,[(5,8),(5,9),(5,11),(5,19),(7,8),(7,9),(7,11),(7,18),(8,9),(8,11),(9,11),(9,18),(11,19),(16,19)],
    (.split 19 16 (.split 11 19 (.leaf 11 [19,16]) (.split 5 19 (.leaf 5 [19,16]) (.split 9 11 (.split 18 9 (.leaf 18 [9,11]) (.split 8 11 (.split 7 11 (.split 18 7 (.leaf 9 [18,7,11]) (.split 9 5 (.split 8 5 (.split 11 5 (.split 7 9 (.split 9 8 (.leaf 7 [9,8,11,5]) (.split 7 8 (.leaf 7 [8,9,11,5]) (.leaf 8 [7,9,11,5]))) (.split 9 8 (.split 7 8 (.leaf 9 [7,8,11,5]) (.leaf 9 [8,7,11,5])) (.leaf 8 [9,7,11,5]))) (.split 7 9 (.split 9 8 (.leaf 7 [9,8,5,11]) (.split 7 8 (.leaf 7 [8,9,5,11]) (.leaf 8 [7,9,5,11]))) (.split 9 8 (.split 7 8 (.leaf 9 [7,8,5,11]) (.leaf 9 [8,7,18])) (.leaf 8 [9,7,18])))) (.leaf 19 [5,8,11])) (.leaf 19 [5,9,11]))) (.leaf 19 [11,7])) (.leaf 19 [11,8]))) (.leaf 19 [11,9])))) (.split 11 19 (.split 5 19 (.split 9 11 (.leaf 9 [11,19]) (.split 18 9 (.split 8 11 (.leaf 8 [11,19]) (.split 7 11 (.leaf 7 [11,19]) (.split 18 7 (.split 9 5 (.leaf 11 [9,5,19]) (.split 8 5 (.leaf 11 [8,5,19]) (.split 11 5 (.split 7 9 (.split 9 8 (.leaf 18 [7,9,8]) (.split 7 8 (.leaf 18 [7,8,9]) (.leaf 11 [5,8,7,9]))) (.split 9 8 (.split 7 8 (.leaf 11 [5,9,7,8]) (.leaf 11 [5,9,8,7])) (.leaf 11 [5,8,9,7]))) (.split 7 9 (.split 9 8 (.leaf 5 [11,7,9,8]) (.split 7 8 (.leaf 5 [11,7,8,9]) (.leaf 5 [11,8,7,9]))) (.split 9 8 (.split 7 8 (.leaf 5 [11,9,7,8]) (.leaf 5 [11,9,8,7])) (.leaf 5 [11,8,9,7])))))) (.leaf 11 [7,18,9])))) (.leaf 11 [9,18]))) (.leaf 16 [19,5])) (.leaf 16 [19,11])))⟩

def template7 : Template :=
  ⟨56,[(11,15),(11,21),(11,24),(12,13),(12,21),(13,21),(15,17),(15,24),(17,24),(17,31),(21,24)],
    (.split 17 31 (.split 24 17 (.leaf 24 [17,31]) (.split 21 24 (.split 24 15 (.leaf 21 [24,15]) (.split 15 17 (.leaf 15 [17,31]) (.split 11 24 (.split 11 15 (.split 21 11 (.leaf 21 [11,15,24]) (.split 13 21 (.leaf 13 [21,24]) (.split 12 21 (.leaf 12 [21,24]) (.split 13 12 (.leaf 11 [21,13,12]) (.leaf 11 [21,12,13]))))) (.leaf 17 [15,11,24])) (.leaf 17 [15,24,11])))) (.leaf 17 [24,21]))) (.split 24 17 (.split 21 24 (.leaf 21 [24,17]) (.split 24 15 (.split 15 17 (.split 11 24 (.leaf 11 [24,15,17]) (.split 11 15 (.leaf 24 [11,15,17]) (.split 21 11 (.split 13 21 (.split 12 21 (.split 13 12 (.leaf 13 [12,21,11]) (.leaf 12 [13,21,11])) (.leaf 24 [21,12])) (.leaf 24 [21,13])) (.leaf 24 [15,11,21])))) (.leaf 31 [17,15])) (.leaf 15 [24,21]))) (.leaf 31 [17,24])))⟩

def template8 : Template :=
  ⟨45,[(7,9),(7,11),(7,13),(7,25),(8,9),(8,11),(8,13),(8,24),(9,11),(9,13),(11,13),(11,25),(13,24),(20,25),(21,24)],
    (.split 20 25 (.split 25 11 (.leaf 20 [25,11]) (.split 25 7 (.leaf 20 [25,7]) (.split 11 13 (.split 13 24 (.leaf 11 [13,24]) (.split 24 21 (.split 8 24 (.leaf 8 [24,21]) (.split 9 13 (.split 7 13 (.split 11 8 (.split 9 8 (.split 13 8 (.split 7 11 (.split 11 9 (.leaf 7 [11,9,13,8]) (.split 7 9 (.leaf 7 [9,11,13,8]) (.leaf 9 [7,11,13,8]))) (.split 11 9 (.split 7 9 (.leaf 11 [7,9,13,8]) (.leaf 11 [9,7,13,8])) (.leaf 9 [11,7,13,8]))) (.split 7 11 (.split 11 9 (.leaf 7 [11,9,8,13]) (.split 7 9 (.leaf 7 [9,11,8,13]) (.leaf 9 [7,11,8,13]))) (.split 11 9 (.split 7 9 (.leaf 11 [7,9,8,13]) (.leaf 11 [9,7,25])) (.leaf 9 [11,7,25])))) (.leaf 24 [8,9,13])) (.leaf 24 [8,11,13])) (.leaf 24 [13,7,25])) (.leaf 24 [13,9]))) (.leaf 21 [24,13]))) (.leaf 13 [11,25])))) (.split 25 11 (.split 25 7 (.split 11 13 (.leaf 25 [11,13]) (.split 13 24 (.split 24 21 (.leaf 13 [24,21]) (.split 8 24 (.split 9 13 (.leaf 9 [13,24]) (.split 7 13 (.leaf 25 [7,13,24]) (.split 11 8 (.leaf 13 [11,8,24]) (.split 9 8 (.leaf 13 [9,8,24]) (.split 13 8 (.split 7 11 (.split 11 9 (.leaf 25 [7,11,9]) (.split 7 9 (.leaf 25 [7,9,11]) (.leaf 13 [8,9,7,11]))) (.split 11 9 (.split 7 9 (.leaf 13 [8,11,7,9]) (.leaf 13 [8,11,9,7])) (.leaf 13 [8,9,11,7]))) (.split 7 11 (.split 11 9 (.leaf 8 [13,7,11,9]) (.split 7 9 (.leaf 8 [13,7,9,11]) (.leaf 8 [13,9,7,11]))) (.split 11 9 (.split 7 9 (.leaf 8 [13,11,7,9]) (.leaf 8 [13,11,9,7])) (.leaf 8 [13,9,11,7])))))))) (.leaf 21 [24,8]))) (.leaf 24 [13,11]))) (.leaf 7 [25,20])) (.leaf 11 [25,20])))⟩

def template9 : Template :=
  ⟨61,[(9,12),(9,16),(9,19),(9,32),(12,14),(12,16),(12,19),(14,16),(14,19),(14,28),(16,19),(16,32),(19,28),(29,32)],
    (.split 32 29 (.split 16 32 (.leaf 16 [32,29]) (.split 9 32 (.leaf 9 [32,29]) (.split 19 16 (.split 28 19 (.leaf 28 [19,16]) (.split 14 16 (.split 28 14 (.leaf 19 [28,14,16]) (.split 19 9 (.split 14 19 (.split 14 12 (.split 19 12 (.split 12 16 (.split 16 9 (.leaf 14 [19,12,16,9]) (.split 12 9 (.leaf 14 [19,12,9,16]) (.leaf 32 [9,12,16]))) (.split 16 9 (.split 12 9 (.leaf 32 [16,12,9]) (.leaf 32 [16,9,12])) (.leaf 32 [9,16,12]))) (.leaf 14 [12,19,28])) (.leaf 12 [14,19,28])) (.split 19 12 (.split 14 12 (.split 12 16 (.split 16 9 (.leaf 19 [14,12,16,9]) (.split 12 9 (.leaf 19 [14,12,9,16]) (.leaf 32 [9,12,16]))) (.split 16 9 (.split 12 9 (.leaf 32 [16,12,9]) (.leaf 32 [16,9,12])) (.leaf 32 [9,16,12]))) (.leaf 19 [12,14,28])) (.leaf 12 [19,14,28]))) (.leaf 32 [9,19,16]))) (.leaf 32 [16,14]))) (.leaf 32 [16,19])))) (.split 16 32 (.split 9 32 (.split 19 16 (.leaf 19 [16,32]) (.split 28 19 (.split 14 16 (.leaf 14 [16,32]) (.split 28 14 (.split 19 9 (.leaf 16 [19,9,32]) (.split 14 19 (.split 19 12 (.leaf 28 [14,19,12]) (.split 14 12 (.leaf 28 [14,12,19]) (.split 12 16 (.split 16 9 (.leaf 12 [16,9,32]) (.split 12 9 (.leaf 12 [9,16,32]) (.leaf 9 [12,16,32]))) (.split 16 9 (.split 12 9 (.leaf 16 [12,9,32]) (.leaf 16 [9,12,14,19])) (.leaf 9 [16,12,14,19]))))) (.split 14 12 (.leaf 28 [19,14,12]) (.split 19 12 (.leaf 28 [19,12,14]) (.split 12 16 (.split 16 9 (.leaf 12 [16,9,32]) (.split 12 9 (.leaf 12 [9,16,32]) (.leaf 9 [12,16,32]))) (.split 16 9 (.split 12 9 (.leaf 16 [12,9,32]) (.leaf 16 [9,12,19,14])) (.leaf 9 [16,12,19,14]))))))) (.leaf 16 [14,28,19]))) (.leaf 16 [19,28]))) (.leaf 29 [32,9])) (.leaf 29 [32,16])))⟩

def template10 : Template :=
  ⟨34,[(7,10),(7,11),(7,16),(10,11),(10,13),(11,13),(11,16),(13,21),(16,18)],
    (.split 21 13 (.split 13 11 (.leaf 21 [13,11]) (.split 11 16 (.split 16 18 (.leaf 11 [16,18]) (.split 13 10 (.leaf 21 [13,10]) (.split 10 11 (.leaf 10 [11,16]) (.split 7 16 (.split 11 7 (.split 10 7 (.leaf 11 [10,7,16]) (.leaf 11 [7,10,13])) (.leaf 7 [11,10,13])) (.leaf 18 [16,7]))))) (.leaf 16 [11,13]))) (.split 13 11 (.split 11 16 (.leaf 13 [11,16]) (.split 16 18 (.split 13 10 (.split 10 11 (.split 7 16 (.leaf 7 [16,18]) (.split 11 7 (.leaf 13 [10,11,7]) (.split 10 7 (.leaf 13 [10,7,11]) (.leaf 16 [7,10,11])))) (.leaf 16 [11,10])) (.leaf 10 [13,21])) (.leaf 18 [16,11]))) (.leaf 11 [13,21])))⟩

def template11 : Template :=
  ⟨34,[(7,10),(7,11),(7,16),(10,11),(10,13),(11,13),(11,16),(13,19),(16,18)],
    (.split 16 18 (.split 11 16 (.leaf 11 [16,18]) (.split 13 11 (.split 19 13 (.leaf 19 [13,11]) (.split 13 10 (.split 10 11 (.split 7 16 (.leaf 7 [16,18]) (.split 11 7 (.leaf 13 [10,11,7]) (.split 10 7 (.leaf 13 [10,7,11]) (.leaf 16 [7,10,11])))) (.leaf 16 [11,10])) (.leaf 10 [13,19]))) (.leaf 16 [11,13]))) (.split 11 16 (.split 13 11 (.leaf 13 [11,16]) (.split 19 13 (.split 13 10 (.leaf 19 [13,10]) (.split 10 11 (.leaf 10 [11,16]) (.split 7 16 (.split 11 7 (.split 10 7 (.leaf 11 [10,7,16]) (.leaf 11 [7,10,13])) (.leaf 7 [11,10,13])) (.leaf 18 [16,7])))) (.leaf 11 [13,19]))) (.leaf 18 [16,11])))⟩

def template12 : Template :=
  ⟨36,[(8,9),(8,13),(8,15),(9,12),(9,15),(12,15),(12,17),(13,15),(13,23)],
    (.split 23 13 (.split 13 15 (.leaf 23 [13,15]) (.split 15 12 (.split 12 17 (.leaf 15 [12,17]) (.split 9 15 (.leaf 9 [15,13]) (.split 9 12 (.split 8 15 (.leaf 8 [15,9,12]) (.split 13 8 (.leaf 23 [13,8]) (.split 8 9 (.leaf 15 [8,9,12]) (.leaf 15 [9,8,13])))) (.leaf 17 [12,9])))) (.leaf 12 [15,13]))) (.split 13 15 (.split 15 12 (.leaf 13 [15,12]) (.split 12 17 (.split 9 15 (.split 9 12 (.leaf 9 [12,17]) (.split 8 15 (.split 13 8 (.split 8 9 (.leaf 13 [8,9,15]) (.leaf 12 [9,8,15])) (.leaf 8 [13,23])) (.leaf 12 [9,15,8]))) (.leaf 13 [15,9])) (.leaf 17 [12,15]))) (.leaf 15 [13,23])))⟩

def template13 : Template :=
  ⟨42,[(9,12),(9,14),(9,17),(12,14),(12,16),(14,16),(14,17),(15,16),(17,25)],
    (.split 25 17 (.split 17 14 (.leaf 25 [17,14]) (.split 14 16 (.split 16 15 (.leaf 14 [16,15]) (.split 12 16 (.split 14 12 (.split 17 9 (.leaf 25 [17,9]) (.split 9 14 (.leaf 9 [14,12,16]) (.split 9 12 (.leaf 14 [9,12,16]) (.leaf 14 [12,9,17])))) (.leaf 12 [14,17])) (.leaf 15 [16,12]))) (.leaf 16 [14,17]))) (.split 17 14 (.split 14 16 (.leaf 17 [14,16]) (.split 16 15 (.split 12 16 (.leaf 12 [16,15]) (.split 14 12 (.leaf 17 [14,12]) (.split 17 9 (.split 9 14 (.split 9 12 (.leaf 17 [9,12,14]) (.leaf 16 [12,9,14])) (.leaf 16 [12,14,9])) (.leaf 9 [17,25])))) (.leaf 15 [16,14]))) (.leaf 14 [17,25])))⟩

def template14 : Template :=
  ⟨51,[(11,17),(11,18),(11,23),(16,17),(16,18),(16,22),(17,18),(17,23),(23,28)],
    (.split 28 23 (.split 23 17 (.leaf 28 [23,17]) (.split 17 18 (.split 23 11 (.leaf 28 [23,11]) (.split 17 16 (.split 16 22 (.leaf 17 [16,22]) (.split 18 16 (.split 11 17 (.leaf 11 [17,18,16]) (.split 11 18 (.leaf 17 [11,18,16]) (.leaf 18 [11,23]))) (.leaf 22 [16,18]))) (.leaf 16 [17,23]))) (.leaf 18 [17,23]))) (.split 23 17 (.split 17 18 (.leaf 23 [17,18]) (.split 23 11 (.split 17 16 (.leaf 23 [17,16]) (.split 16 22 (.split 18 16 (.leaf 18 [16,22]) (.split 11 17 (.split 11 18 (.leaf 23 [11,18]) (.leaf 16 [18,11,17])) (.leaf 16 [18,17,11]))) (.leaf 22 [16,17]))) (.leaf 11 [23,28]))) (.leaf 17 [23,28])))⟩

def template15 : Template :=
  ⟨34,[(4,7),(4,8),(4,9),(4,12),(7,8),(7,12),(7,19),(8,9),(8,12),(8,19),(9,12),(9,13),(12,13),(15,19)],
    (.split 19 15 (.split 8 19 (.leaf 8 [19,15]) (.split 7 19 (.leaf 7 [19,15]) (.split 12 8 (.split 12 7 (.split 9 8 (.split 8 7 (.split 9 12 (.leaf 9 [12,8,7]) (.leaf 12 [9,8,7])) (.split 9 12 (.leaf 9 [12,7,8]) (.split 13 12 (.leaf 13 [12,9,8]) (.split 13 9 (.leaf 12 [13,9,8]) (.split 12 4 (.split 9 4 (.split 4 8 (.split 4 7 (.leaf 12 [9,4,7,8]) (.leaf 19 [7,4,8])) (.leaf 19 [7,8,4])) (.leaf 12 [4,9,13])) (.leaf 4 [12,9,13])))))) (.leaf 19 [8,9])) (.leaf 19 [7,12,8])) (.leaf 19 [8,12])))) (.split 8 19 (.split 7 19 (.split 12 8 (.leaf 12 [8,19]) (.split 12 7 (.leaf 8 [12,7,19]) (.split 9 8 (.leaf 9 [8,19]) (.split 8 7 (.split 9 12 (.split 13 12 (.split 13 9 (.split 12 4 (.leaf 13 [9,12,4]) (.split 9 4 (.leaf 13 [9,4,12]) (.split 4 8 (.leaf 4 [8,7,19]) (.split 4 7 (.leaf 8 [4,7,19]) (.leaf 8 [7,4,9,12]))))) (.leaf 8 [9,13,12])) (.leaf 8 [9,12,13])) (.leaf 8 [7,12,9])) (.split 9 12 (.leaf 7 [8,9,12]) (.leaf 7 [8,12,9])))))) (.leaf 15 [19,7])) (.leaf 15 [19,8])))⟩

def template16 : Template :=
  ⟨35,[(6,8),(6,10),(6,11),(8,10),(8,11),(8,15),(9,10),(9,11),(9,19),(10,11),(10,15),(15,20)],
    (.split 20 15 (.split 15 10 (.leaf 20 [15,10]) (.split 15 8 (.leaf 20 [15,8]) (.split 10 11 (.split 8 11 (.split 8 10 (.split 11 9 (.leaf 8 [10,11,9]) (.split 10 9 (.leaf 8 [10,9,11]) (.split 9 19 (.split 6 11 (.split 6 10 (.split 8 6 (.leaf 8 [6,10,15]) (.leaf 6 [8,10,15])) (.leaf 9 [10,6,11])) (.leaf 9 [10,11,6])) (.leaf 19 [9,10,11])))) (.split 11 9 (.leaf 10 [8,11,9]) (.split 10 9 (.split 9 19 (.leaf 10 [9,19]) (.leaf 19 [9,11])) (.leaf 9 [10,8,11])))) (.leaf 10 [11,8,15])) (.leaf 11 [10,15])))) (.split 15 10 (.split 15 8 (.split 10 11 (.leaf 15 [10,11]) (.split 8 11 (.leaf 15 [8,11,10]) (.split 8 10 (.split 11 9 (.split 10 9 (.leaf 11 [8,10,9]) (.split 9 19 (.leaf 11 [9,19]) (.leaf 19 [9,10]))) (.leaf 9 [11,8,10])) (.split 11 9 (.split 10 9 (.split 9 19 (.leaf 11 [10,9,19]) (.split 6 11 (.leaf 6 [11,10,9]) (.split 6 10 (.leaf 11 [6,10,9]) (.split 8 6 (.leaf 15 [10,8,6]) (.leaf 15 [10,6,8]))))) (.leaf 11 [9,10,8])) (.leaf 9 [11,10,8]))))) (.leaf 8 [15,20])) (.leaf 10 [15,20])))⟩

def template17 : Template :=
  ⟨49,[(9,10),(9,11),(9,12),(9,17),(10,11),(10,12),(10,27),(11,12),(11,17),(11,19),(12,17),(12,27),(17,19),(22,27)],
    (.split 22 27 (.split 27 12 (.leaf 22 [27,12]) (.split 27 10 (.leaf 22 [27,10]) (.split 12 17 (.split 12 11 (.split 10 11 (.split 10 12 (.split 11 17 (.leaf 10 [12,11,17]) (.leaf 10 [12,17,11])) (.split 11 17 (.leaf 12 [10,11,17]) (.split 11 19 (.leaf 12 [17,11,19]) (.split 17 19 (.leaf 12 [17,19,11]) (.split 12 9 (.split 9 11 (.split 9 17 (.split 10 9 (.leaf 12 [10,9,17,11]) (.leaf 12 [9,10,27])) (.leaf 19 [17,9,11])) (.leaf 19 [17,11,9])) (.leaf 9 [12,10,27])))))) (.leaf 12 [11,10,27])) (.leaf 11 [12,27])) (.leaf 17 [12,27])))) (.split 27 12 (.split 27 10 (.split 12 17 (.leaf 27 [12,17]) (.split 12 11 (.leaf 27 [12,11]) (.split 10 11 (.leaf 27 [10,11,12]) (.split 10 12 (.split 11 17 (.split 11 19 (.split 17 19 (.split 12 9 (.leaf 27 [10,12,9]) (.split 9 11 (.leaf 9 [11,17,19]) (.split 9 17 (.leaf 11 [9,17,19]) (.split 10 9 (.leaf 27 [10,9,12]) (.leaf 11 [17,9,10,12]))))) (.leaf 11 [19,17,12])) (.leaf 19 [11,17,12])) (.leaf 17 [11,10,12])) (.split 11 17 (.leaf 11 [17,12,10]) (.leaf 17 [11,12,10])))))) (.leaf 10 [27,22])) (.leaf 12 [27,22])))⟩

def template18 : Template :=
  ⟨35,[(5,8),(5,9),(5,11),(5,16),(7,8),(7,9),(7,11),(7,18),(8,9),(8,11),(9,11),(9,18),(11,16),(16,19),(17,18)],
    (.split 19 16 (.split 16 11 (.leaf 19 [16,11]) (.split 16 5 (.leaf 19 [16,5]) (.split 11 9 (.split 9 18 (.leaf 11 [9,18]) (.split 18 17 (.split 7 18 (.leaf 7 [18,17]) (.split 11 7 (.split 5 9 (.split 9 7 (.split 8 7 (.split 8 9 (.split 11 8 (.split 5 11 (.leaf 5 [11,8,9,7]) (.split 5 8 (.leaf 11 [5,8,9,7]) (.leaf 11 [8,5,9,7]))) (.split 5 11 (.split 5 8 (.leaf 5 [8,11,9,7]) (.leaf 8 [5,11,9,7])) (.leaf 8 [11,5,9,7]))) (.leaf 18 [9,8,7])) (.leaf 18 [9,7,8])) (.split 8 9 (.split 8 7 (.split 11 8 (.split 5 11 (.leaf 5 [11,8,7,9]) (.split 5 8 (.leaf 11 [5,8,7,9]) (.leaf 11 [8,5,16]))) (.split 5 11 (.split 5 8 (.leaf 5 [8,11,7,9]) (.leaf 8 [5,11,7,9])) (.leaf 8 [11,5,16]))) (.leaf 18 [7,8,9])) (.leaf 18 [7,9,8]))) (.leaf 18 [9,5,16])) (.leaf 18 [7,11,9]))) (.leaf 17 [18,9]))) (.leaf 9 [11,16])))) (.split 16 11 (.split 16 5 (.split 11 9 (.leaf 16 [11,9]) (.split 9 18 (.split 18 17 (.leaf 9 [18,17]) (.split 7 18 (.split 11 7 (.leaf 9 [11,7,18]) (.split 5 9 (.leaf 16 [5,9,18]) (.split 9 7 (.split 8 9 (.leaf 8 [9,7,18]) (.split 8 7 (.leaf 9 [8,7,18]) (.split 11 8 (.split 5 11 (.leaf 16 [5,11,8]) (.split 5 8 (.leaf 9 [7,11,5,8]) (.leaf 9 [7,11,8,5]))) (.split 5 11 (.split 5 8 (.leaf 16 [5,8,11]) (.leaf 9 [7,8,5,11])) (.leaf 9 [7,8,11,5]))))) (.split 8 7 (.leaf 8 [7,9,18]) (.split 8 9 (.leaf 7 [8,9,18]) (.split 11 8 (.split 5 11 (.leaf 7 [9,5,11,8]) (.split 5 8 (.leaf 7 [9,11,5,8]) (.leaf 7 [9,11,8,5]))) (.split 5 11 (.split 5 8 (.leaf 7 [9,5,8,11]) (.leaf 7 [9,8,5,11])) (.leaf 7 [9,8,11,5])))))))) (.leaf 17 [18,7]))) (.leaf 18 [9,11]))) (.leaf 5 [16,19])) (.leaf 11 [16,19])))⟩

def template19 : Template :=
  ⟨56,[(4,6),(4,11),(4,14),(4,21),(4,24),(6,11),(6,14),(6,15),(6,21),(10,20),(10,21),(10,26),(11,14),(11,21),(11,24),(14,15),(14,21),(14,24),(15,20),(15,21),(20,21),(20,26),(26,30)],
    (.split 26 30 (.split 20 26 (.leaf 20 [26,30]) (.split 21 20 (.split 10 26 (.leaf 10 [26,30]) (.split 15 20 (.split 21 10 (.split 15 21 (.split 20 10 (.leaf 15 [21,20,10]) (.leaf 15 [21,10,20])) (.split 20 10 (.leaf 21 [15,20,10]) (.split 14 21 (.leaf 14 [21,15,20]) (.split 14 15 (.leaf 21 [14,15,20]) (.split 24 14 (.split 11 21 (.leaf 11 [21,15,20]) (.split 11 14 (.split 24 11 (.split 6 21 (.leaf 6 [21,15,20]) (.split 6 15 (.leaf 21 [6,15,20]) (.split 11 6 (.split 4 21 (.leaf 4 [21,15,20]) (.split 24 4 (.split 14 6 (.split 11 4 (.split 4 14 (.leaf 24 [11,4,14,6]) (.split 4 6 (.leaf 21 [15,14,4,6]) (.leaf 21 [15,14,6,4]))) (.leaf 24 [4,11,14,6])) (.split 4 14 (.split 11 4 (.split 4 6 (.leaf 24 [11,4,6,14]) (.leaf 21 [15,6,4,14])) (.leaf 24 [4,11,6,14])) (.leaf 21 [15,6,14,4]))) (.leaf 21 [4,24,11,6]))) (.leaf 21 [15,6,11,14])))) (.leaf 21 [11,24,14])) (.leaf 21 [15,14,11]))) (.leaf 21 [15,14,24])))))) (.leaf 26 [10,21,20])) (.leaf 26 [20,15]))) (.leaf 26 [20,21]))) (.split 20 26 (.split 21 20 (.leaf 21 [20,26]) (.split 10 26 (.split 15 20 (.leaf 15 [20,26]) (.split 21 10 (.leaf 20 [21,10,26]) (.split 15 21 (.split 20 10 (.split 14 21 (.split 14 15 (.split 24 14 (.leaf 24 [14,15,21]) (.split 11 21 (.split 11 14 (.leaf 11 [14,15,21]) (.split 24 11 (.leaf 14 [24,11,21]) (.split 6 21 (.split 6 15 (.split 11 6 (.leaf 14 [11,6,15,21]) (.split 4 21 (.split 24 4 (.leaf 6 [11,24,4,21]) (.split 14 6 (.split 4 14 (.leaf 4 [14,6,15,21]) (.split 11 4 (.leaf 14 [6,11,4,24]) (.split 4 6 (.leaf 14 [4,6,15,21]) (.leaf 14 [6,4,11,24])))) (.split 11 4 (.leaf 6 [14,11,4,24]) (.split 4 14 (.split 4 6 (.leaf 4 [6,14,15,21]) (.leaf 6 [4,14,15,21])) (.leaf 6 [14,4,11,24]))))) (.leaf 20 [15,21,4]))) (.leaf 20 [15,6,21])) (.leaf 20 [15,21,6])))) (.leaf 20 [15,21,11]))) (.leaf 20 [15,14,21])) (.leaf 20 [15,21,14])) (.leaf 10 [20,15,21])) (.split 20 10 (.leaf 20 [10,21,15]) (.leaf 10 [20,21,15]))))) (.leaf 30 [26,10]))) (.leaf 30 [26,20])))⟩

def template20 : Template :=
  ⟨35,[(2,5),(2,8),(2,9),(2,11),(5,7),(5,8),(5,9),(5,11),(6,8),(6,10),(6,11),(7,9),(7,11),(7,19),(8,9),(8,10),(8,11),(9,11),(9,19),(10,11),(16,19)],
    (.split 19 16 (.split 9 19 (.leaf 9 [19,16]) (.split 7 19 (.leaf 7 [19,16]) (.split 11 9 (.split 11 7 (.split 8 9 (.split 9 7 (.split 10 11 (.leaf 10 [11,9,7]) (.split 10 8 (.leaf 11 [10,8,9,7]) (.split 5 7 (.split 5 9 (.split 8 11 (.split 11 5 (.leaf 8 [11,5,9,7]) (.split 8 5 (.leaf 8 [5,11,9,7]) (.leaf 5 [8,11,9,7]))) (.split 11 5 (.split 8 5 (.leaf 11 [8,5,9,7]) (.leaf 11 [5,8,9,7])) (.leaf 5 [11,8,9,7]))) (.leaf 19 [9,5,7])) (.leaf 19 [9,7,5])))) (.split 10 11 (.leaf 10 [11,7,9]) (.split 10 8 (.leaf 11 [10,8,9]) (.split 5 9 (.split 5 7 (.split 2 9 (.split 11 5 (.split 8 11 (.leaf 8 [11,5,7,9]) (.split 8 5 (.leaf 11 [8,5,7,9]) (.split 2 11 (.leaf 2 [11,5,8,10]) (.split 2 5 (.leaf 11 [2,5,8,10]) (.split 8 2 (.split 6 11 (.leaf 6 [11,5,8,2,9]) (.split 6 8 (.leaf 11 [6,8,2,9]) (.split 10 6 (.leaf 11 [5,8,10,6]) (.leaf 11 [5,8,6,10])))) (.leaf 11 [5,2,8,10])))))) (.split 8 5 (.leaf 8 [5,11,7,9]) (.split 8 11 (.leaf 5 [8,11,7,9]) (.split 10 6 (.leaf 5 [11,8,10,6]) (.split 6 8 (.split 6 11 (.split 8 2 (.leaf 6 [11,8,2,9]) (.split 2 11 (.split 2 5 (.leaf 2 [5,11,8,10]) (.leaf 5 [2,11,8,10])) (.leaf 5 [11,2,8,10]))) (.leaf 5 [11,6,8,9])) (.leaf 5 [11,8,6,10])))))) (.leaf 19 [7,9,2])) (.leaf 19 [7,5,9])) (.leaf 19 [7,9,5]))))) (.leaf 19 [9,8])) (.leaf 19 [7,11,9])) (.leaf 19 [9,11])))) (.split 9 19 (.split 7 19 (.split 11 9 (.leaf 11 [9,19]) (.split 11 7 (.leaf 9 [11,7,19]) (.split 8 9 (.leaf 8 [9,19]) (.split 9 7 (.split 10 11 (.split 10 8 (.split 5 9 (.leaf 5 [9,7,19]) (.split 5 7 (.leaf 9 [5,7,19]) (.split 2 9 (.leaf 2 [9,7,19]) (.split 11 5 (.split 8 5 (.split 8 11 (.split 10 6 (.split 6 8 (.leaf 10 [6,8,11,5]) (.split 6 11 (.leaf 9 [8,6,11,5]) (.split 8 2 (.split 2 11 (.leaf 9 [8,2,11,6]) (.split 2 5 (.leaf 10 [8,11,2,5]) (.leaf 10 [8,11,5,2]))) (.leaf 9 [2,8,11,6])))) (.leaf 6 [10,8,11,5])) (.leaf 9 [7,11,8,5])) (.leaf 9 [7,11,5,8])) (.split 8 11 (.split 8 5 (.split 2 11 (.split 2 5 (.split 8 2 (.leaf 10 [8,2,5,11]) (.split 6 11 (.split 6 8 (.split 10 6 (.leaf 10 [6,8,5,11]) (.leaf 6 [10,8,5,11])) (.leaf 9 [2,8,6,11])) (.leaf 9 [2,8,5,11,6]))) (.leaf 10 [8,5,2,11])) (.leaf 10 [8,5,11,2])) (.leaf 9 [7,5,8,11])) (.leaf 9 [7,5,11,8])))))) (.leaf 9 [8,10,11])) (.leaf 9 [7,11,10])) (.split 10 11 (.split 10 8 (.split 5 7 (.leaf 5 [7,9,19]) (.split 5 9 (.leaf 7 [5,9,19]) (.split 8 11 (.split 11 5 (.leaf 7 [9,8,11,5]) (.split 8 5 (.leaf 7 [9,8,5,11]) (.leaf 7 [9,5,8,11]))) (.split 11 5 (.split 8 5 (.leaf 7 [9,11,8,5]) (.leaf 7 [9,11,5,8])) (.leaf 7 [9,5,11,8]))))) (.leaf 7 [9,8,10,11])) (.leaf 7 [9,11,10])))))) (.leaf 16 [19,7])) (.leaf 16 [19,9])))⟩

def template21 : Template :=
  ⟨42,[(3,5),(3,6),(3,7),(3,9),(3,17),(5,6),(5,9),(5,14),(5,17),(6,7),(6,9),(6,14),(6,17),(7,9),(7,17),(7,26),(9,17),(9,26),(11,14),(11,17),(14,17)],
    (.split 26 9 (.split 9 17 (.leaf 26 [9,17]) (.split 26 7 (.split 7 17 (.leaf 26 [7,17]) (.split 7 9 (.split 17 14 (.split 17 11 (.split 9 6 (.leaf 26 [7,9,6]) (.split 7 6 (.leaf 26 [7,6,9]) (.split 6 14 (.split 9 5 (.leaf 26 [7,9,5]) (.split 5 14 (.split 9 3 (.leaf 26 [7,9,3]) (.split 7 3 (.leaf 26 [7,3,9]) (.split 14 11 (.split 6 17 (.leaf 6 [17,14,11]) (.leaf 17 [6,14,11])) (.split 6 17 (.leaf 6 [17,11,14]) (.split 5 17 (.leaf 5 [17,11,14]) (.split 6 5 (.split 3 17 (.leaf 3 [17,11,14]) (.split 3 6 (.leaf 17 [3,6,5,14]) (.split 3 5 (.leaf 17 [6,3,5,14]) (.leaf 17 [6,5,3,7,9])))) (.leaf 17 [5,6,7,9]))))))) (.leaf 17 [14,5,9]))) (.leaf 17 [14,6,7,9])))) (.leaf 11 [17,7,9])) (.leaf 14 [17,7,9])) (.split 17 14 (.split 17 11 (.split 7 6 (.leaf 26 [9,7,6]) (.split 9 6 (.leaf 26 [9,6,7]) (.split 6 14 (.split 7 3 (.leaf 26 [9,7,3]) (.split 9 3 (.leaf 26 [9,3,7]) (.split 14 11 (.split 6 17 (.leaf 6 [17,14,11]) (.leaf 17 [6,14,11])) (.split 6 17 (.leaf 6 [17,11,14]) (.split 3 17 (.leaf 3 [17,11,14]) (.split 5 17 (.leaf 5 [17,11,14]) (.split 5 14 (.split 6 5 (.split 9 5 (.leaf 17 [6,9,5,14]) (.leaf 17 [6,5,9,7])) (.leaf 17 [5,6,9,7])) (.leaf 17 [11,14,5])))))))) (.leaf 17 [14,6,9])))) (.leaf 11 [17,9,7])) (.leaf 14 [17,9,7])))) (.split 7 17 (.split 9 6 (.leaf 7 [26,9,6]) (.split 7 6 (.split 9 5 (.leaf 7 [26,9,5]) (.split 9 3 (.leaf 7 [26,9,3]) (.split 7 3 (.split 6 17 (.split 17 14 (.leaf 7 [6,17,14]) (.split 6 14 (.leaf 6 [14,17,9]) (.leaf 14 [6,17,9]))) (.split 17 14 (.split 6 14 (.leaf 7 [17,6,14]) (.leaf 17 [14,6,9])) (.leaf 14 [17,6,9]))) (.leaf 3 [7,26,9])))) (.leaf 6 [7,26,9]))) (.leaf 17 [7,26,9])))) (.split 9 17 (.split 26 7 (.split 7 17 (.leaf 9 [26,7,17]) (.split 9 6 (.split 7 6 (.leaf 9 [26,7,6]) (.split 9 5 (.split 9 3 (.split 7 3 (.leaf 9 [26,7,3]) (.split 6 17 (.split 17 14 (.leaf 9 [6,17,14]) (.split 6 14 (.leaf 6 [14,17,7]) (.leaf 14 [6,17,7]))) (.split 17 14 (.split 6 14 (.leaf 9 [17,6,14]) (.leaf 17 [14,6,7])) (.leaf 14 [17,6,7])))) (.leaf 3 [9,26,7])) (.leaf 5 [9,26,7]))) (.leaf 6 [9,26,7]))) (.split 7 17 (.split 7 9 (.split 17 14 (.leaf 7 [9,17,14]) (.split 17 11 (.leaf 7 [9,17,11]) (.split 7 6 (.split 9 6 (.split 6 14 (.leaf 9 [6,14,17]) (.split 7 3 (.split 9 3 (.split 14 11 (.split 6 17 (.split 3 17 (.split 5 17 (.split 5 14 (.leaf 5 [14,11,17]) (.split 6 5 (.leaf 7 [9,6,5,17]) (.split 9 5 (.leaf 7 [9,5,6,17]) (.leaf 14 [5,9,6,17])))) (.leaf 14 [11,17,5])) (.leaf 14 [11,17,3])) (.leaf 14 [11,17,6])) (.split 6 17 (.leaf 11 [14,6,17]) (.leaf 11 [14,17,6]))) (.leaf 7 [3,9,26])) (.leaf 3 [7,9,26]))) (.leaf 7 [6,9,26])) (.leaf 6 [7,9,26])))) (.split 17 14 (.leaf 9 [7,17,14]) (.split 17 11 (.leaf 9 [7,17,11]) (.split 9 6 (.split 7 6 (.split 6 14 (.leaf 9 [7,6,14,17]) (.split 9 5 (.split 5 14 (.leaf 9 [5,14,17]) (.split 9 3 (.split 7 3 (.split 14 11 (.split 6 17 (.split 5 17 (.split 6 5 (.leaf 9 [7,6,5,17]) (.split 3 17 (.split 3 6 (.split 3 5 (.leaf 9 [7,3,5,6,17]) (.leaf 14 [5,3,6,17])) (.leaf 14 [5,6,3,17])) (.leaf 14 [11,17,3]))) (.leaf 14 [11,17,5])) (.leaf 14 [11,17,6])) (.split 6 17 (.leaf 11 [14,6,17]) (.leaf 11 [14,17,6]))) (.leaf 9 [3,7,26])) (.leaf 3 [9,7,26]))) (.leaf 5 [9,7,26]))) (.leaf 9 [6,7,26])) (.leaf 6 [9,7,26]))))) (.leaf 17 [7,26]))) (.leaf 17 [9,26])))⟩

def forbiddenTemplates : List Template :=
  [template0,template1,template2,template3,template4,template5,template6,template7,template8,template9,template10,template11,template12,template13,template14,template15,template16,template17,template18,template19,template20,template21]

private theorem templates_checked : forbiddenTemplates.all
    (fun c => checkTree c.width c.meetings [] c.tree) = true := by decide +kernel

end Layout

/-- Returns true only if a verified obstruction applies to this complete or
partial list of fixed vertical batches. A false result makes no feasibility claim. -/
def rejectLayout (n H : Nat) (trace : List Batch) : Bool :=
  Layout.forbiddenTemplates.any (Layout.applies n H trace)

/-- Rejection persists when further batches are appended or otherwise added.
A matching obstruction already excludes all extensions of that partial history. -/
theorem rejectLayout_mono {n H : Nat} {trace extended : List Batch}
    (sub : ∀ b ∈ trace, b ∈ extended) (h : rejectLayout n H trace = true) :
    rejectLayout n H extended = true := by
  obtain ⟨c,hc,ok⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨c,hc,?_⟩
  simp only [Layout.applies,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok ⊢
  refine ⟨ok.1,fun ab hab => ?_⟩
  have old := ok.2 ab hab
  simp only [Layout.meeting,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at old ⊢
  obtain ⟨hne,u,hu,hua,v,hv,hvb,hlt⟩ := old
  exact ⟨hne,u,sub u hu,hua,v,sub v hv,hvb,hlt⟩

theorem rejectLayout_sound {n H : Nat} {trace : List Batch}
    (hc : rejectLayout n H trace = true) :
    ¬ ∃ tiles, GridPacking n H tiles ∧ Realizes tiles trace := by
  rintro ⟨tiles,G,hr⟩
  obtain ⟨c,hc',hap⟩ := List.any_eq_true.mp hc
  exact Layout.template_sound c (List.all_eq_true.mp Layout.templates_checked c hc') hap G hr

/-- A forbidden layout at width W also forbids the same prescribed vertical
overlaps in any narrower strip. -/
theorem rejectLayout_of_le {n W H : Nat} {trace : List Batch}
    (hn : n ≤ W) (h : rejectLayout W H trace = true) : rejectLayout n H trace = true := by
  obtain ⟨c,hc,ok⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨c,hc,?_⟩
  simp only [Layout.applies,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  exact ⟨le_trans hn ok.1,ok.2⟩

theorem rejected_prefix_impossible {n H : Nat} {trace extended : List Batch}
    (sub : ∀ b ∈ trace, b ∈ extended) (h : rejectLayout n H trace = true) :
    ¬ ∃ tiles, GridPacking n H tiles ∧ Realizes tiles extended :=
  rejectLayout_sound (rejectLayout_mono sub h)

/-- Complete fixture list of the 79 exceptional vertical schedules at the proposed upper targets. -/
def layoutCases : List (Nat × Nat × List Batch) :=
  [
    (34,50,[⟨0,{14,20}⟩,⟨14,{5,9}⟩,⟨19,{1,4}⟩,⟨20,{3,18}⟩,⟨23,{16}⟩,⟨38,{7,11}⟩,⟨39,{6,10}⟩,⟨45,{13}⟩,⟨49,{21}⟩]),
    (34,50,[⟨0,{14,20}⟩,⟨14,{5,9}⟩,⟨19,{1,4}⟩,⟨20,{3,18}⟩,⟨23,{16}⟩,⟨38,{7,11}⟩,⟨39,{6,10}⟩,⟨45,{13}⟩,⟨49,{2,19}⟩]),
    (34,50,[⟨0,{15,19}⟩,⟨15,{7,8}⟩,⟨19,{3,4,12}⟩,⟨22,{1,9}⟩,⟨23,{13}⟩,⟨31,{5,16}⟩,⟨36,{18}⟩,⟨47,{6,10}⟩]),
    (35,62,[⟨0,{16,19}⟩,⟨16,{5,11}⟩,⟨19,{2,8,9}⟩,⟨21,{7}⟩,⟨27,{1,18}⟩,⟨28,{17}⟩,⟨45,{14,21}⟩,⟨59,{4,10}⟩]),
    (35,62,[⟨0,{16,19}⟩,⟨16,{5,11}⟩,⟨19,{2,8,9}⟩,⟨21,{7}⟩,⟨27,{1,18}⟩,⟨28,{17}⟩,⟨45,{15,20}⟩,⟨60,{3,12}⟩]),
    (35,62,[⟨0,{17,18}⟩,⟨17,{1,16}⟩,⟨18,{19}⟩,⟨33,{7,9}⟩,⟨37,{3,5,11}⟩,⟨40,{10}⟩,⟨42,{6,8}⟩,⟨48,{2,15}⟩,⟨50,{20}⟩]),
    (35,62,[⟨0,{17,18}⟩,⟨17,{1,16}⟩,⟨18,{19}⟩,⟨33,{7,9}⟩,⟨37,{3,5,11}⟩,⟨40,{2,8}⟩,⟨42,{6,10}⟩,⟨48,{4,21}⟩,⟨52,{14}⟩]),
    (35,62,[⟨0,{17,18}⟩,⟨17,{1,7,9}⟩,⟨18,{8,11}⟩,⟨24,{2,5}⟩,⟨26,{19}⟩,⟨29,{16}⟩,⟨45,{14,21}⟩,⟨59,{4,10}⟩]),
    (35,62,[⟨0,{17,18}⟩,⟨17,{1,7,9}⟩,⟨18,{8,11}⟩,⟨24,{2,5}⟩,⟨26,{19}⟩,⟨29,{16}⟩,⟨45,{15,20}⟩,⟨60,{3,12}⟩]),
    (35,62,[⟨0,{17,18}⟩,⟨17,{1,7,9}⟩,⟨18,{8,11}⟩,⟨24,{2,5}⟩,⟨26,{3,16}⟩,⟨29,{19}⟩,⟨42,{6,10}⟩,⟨48,{4,21}⟩,⟨52,{14}⟩]),
    (36,60,[⟨0,{16,20}⟩,⟨16,{5,11}⟩,⟨20,{1,19}⟩,⟨21,{6}⟩,⟨27,{17}⟩,⟨39,{7,12}⟩,⟨44,{2,15}⟩,⟨46,{9}⟩,⟨51,{4,8}⟩,⟨55,{13}⟩,⟨59,{23}⟩]),
    (42,61,[⟨0,{19,23}⟩,⟨19,{4,15}⟩,⟨23,{11,16}⟩,⟨34,{12,14}⟩,⟨39,{7,9}⟩,⟨46,{2,17}⟩,⟨48,{25}⟩]),
    (42,61,[⟨0,{11,14,17}⟩,⟨11,{5,6}⟩,⟨14,{2,3,9}⟩,⟨16,{7}⟩,⟨17,{26}⟩,⟨23,{16}⟩,⟨39,{4,12}⟩,⟨43,{8,22}⟩,⟨51,{20}⟩]),
    (45,86,[⟨0,{22,23}⟩,⟨22,{1,21}⟩,⟨23,{24}⟩,⟨43,{8,13}⟩,⟨47,{4,9,11}⟩,⟨51,{5,7}⟩,⟨56,{2,25}⟩,⟨58,{20}⟩,⟨78,{3,17}⟩,⟨81,{28}⟩]),
    (45,86,[⟨0,{22,23}⟩,⟨22,{1,21}⟩,⟨23,{24}⟩,⟨43,{8,13}⟩,⟨47,{4,9,11}⟩,⟨51,{5,7}⟩,⟨56,{2,25}⟩,⟨58,{20}⟩,⟨78,{3,17}⟩,⟨81,{10,18}⟩]),
    (45,86,[⟨0,{22,23}⟩,⟨22,{1,21}⟩,⟨23,{24}⟩,⟨43,{8,13}⟩,⟨47,{4,9,11}⟩,⟨51,{5,7}⟩,⟨56,{2,25}⟩,⟨58,{20}⟩,⟨78,{3,17}⟩,⟨81,{12,16}⟩]),
    (45,86,[⟨0,{22,23}⟩,⟨22,{1,21}⟩,⟨23,{24}⟩,⟨43,{8,13}⟩,⟨47,{4,9,11}⟩,⟨51,{5,7}⟩,⟨56,{2,25}⟩,⟨58,{20}⟩,⟨78,{3,17}⟩,⟨81,{6,10,12}⟩]),
    (49,96,[⟨0,{23,26}⟩,⟨23,{8,15}⟩,⟨26,{5,21}⟩,⟨31,{13}⟩,⟨38,{6,9}⟩,⟨44,{19}⟩,⟨47,{14,16}⟩,⟨61,{2,12}⟩,⟨63,{10,27}⟩,⟨73,{22}⟩,⟨90,{7,20}⟩,⟨95,{4,18}⟩]),
    (49,96,[⟨0,{23,26}⟩,⟨23,{8,15}⟩,⟨26,{5,21}⟩,⟨31,{13}⟩,⟨38,{6,9}⟩,⟨44,{19}⟩,⟨47,{14,16}⟩,⟨61,{2,12}⟩,⟨63,{10,27}⟩,⟨73,{22}⟩,⟨90,{7,20}⟩,⟨95,{1,3,18}⟩]),
    (49,96,[⟨0,{23,26}⟩,⟨23,{8,15}⟩,⟨26,{5,21}⟩,⟨31,{13}⟩,⟨38,{6,9}⟩,⟨44,{19}⟩,⟨47,{14,16}⟩,⟨61,{2,12}⟩,⟨63,{10,27}⟩,⟨73,{22}⟩,⟨90,{7,20}⟩,⟨95,{1,4,17}⟩]),
    (49,96,[⟨0,{24,25}⟩,⟨24,{1,23}⟩,⟨25,{26}⟩,⟨47,{4,19}⟩,⟨51,{13,17}⟩,⟨64,{2,11}⟩,⟨66,{9,12}⟩,⟨68,{7,10}⟩,⟨75,{27}⟩,⟨78,{22}⟩]),
    (51,125,[⟨0,{25,26}⟩,⟨25,{1,24}⟩,⟨26,{27}⟩,⟨49,{4,6,14}⟩,⟨53,{2,29}⟩,⟨55,{8}⟩,⟨63,{22}⟩,⟨82,{3,10,16}⟩,⟨85,{7,18}⟩,⟨92,{17}⟩,⟨98,{5,11}⟩,⟨103,{23}⟩,⟨109,{28}⟩]),
    (56,124,[⟨0,{27,29}⟩,⟨27,{2,25}⟩,⟨29,{31}⟩,⟨52,{8,17}⟩,⟨60,{9,30}⟩,⟨69,{26}⟩,⟨90,{10,20}⟩,⟨95,{5,21}⟩,⟨100,{15}⟩,⟨110,{6,14}⟩,⟨115,{4,11}⟩,⟨116,{3,24}⟩,⟨119,{7}⟩]),
    (56,124,[⟨0,{27,29}⟩,⟨27,{2,25}⟩,⟨29,{31}⟩,⟨52,{8,17}⟩,⟨60,{15,24}⟩,⟨69,{6,11}⟩,⟨75,{21}⟩,⟨80,{4,7}⟩,⟨84,{3,12,13}⟩,⟨87,{10}⟩,⟨96,{33}⟩,⟨97,{23}⟩,⟨120,{5,18}⟩]),
    (56,124,[⟨0,{27,29}⟩,⟨27,{2,25}⟩,⟨29,{31}⟩,⟨52,{8,17}⟩,⟨60,{15,24}⟩,⟨69,{6,11}⟩,⟨75,{21}⟩,⟨80,{4,7}⟩,⟨84,{3,12,13}⟩,⟨87,{10}⟩,⟨96,{33}⟩,⟨97,{23}⟩,⟨120,{9,14}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{19,39}⟩,⟨119,{7,12}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{22,36}⟩,⟨122,{4,18}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{22,36}⟩,⟨122,{5,17}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{22,36}⟩,⟨122,{7,15}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{23,35}⟩,⟨123,{4,19}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{23,35}⟩,⟨123,{5,18}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{23,35}⟩,⟨123,{2,4,17}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{23,35}⟩,⟨123,{8,15}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{23,35}⟩,⟨123,{4,7,12}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{23,35}⟩,⟨123,{2,4,5,12}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{27,31}⟩]),
    (58,125,[⟨0,{25,33}⟩,⟨25,{9,16}⟩,⟨33,{1,11,21}⟩,⟨34,{10}⟩,⟨41,{3,13}⟩,⟨44,{24}⟩,⟨54,{14,20}⟩,⟨68,{6,32}⟩,⟨74,{26}⟩,⟨100,{28,30}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{19,39}⟩,⟨119,{7,12}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{22,36}⟩,⟨122,{4,18}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{22,36}⟩,⟨122,{5,17}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{22,36}⟩,⟨122,{7,15}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{23,35}⟩,⟨123,{4,19}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{23,35}⟩,⟨123,{5,18}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{23,35}⟩,⟨123,{2,4,17}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{23,35}⟩,⟨123,{8,15}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{23,35}⟩,⟨123,{4,7,12}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{23,35}⟩,⟨123,{2,4,5,12}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{27,31}⟩]),
    (58,125,[⟨0,{26,32}⟩,⟨26,{6,20}⟩,⟨32,{14,24}⟩,⟨46,{13,21}⟩,⟨56,{3,10,11}⟩,⟨59,{16}⟩,⟨66,{1,9}⟩,⟨67,{33}⟩,⟨75,{25}⟩,⟨100,{28,30}⟩]),
    (60,138,[⟨0,{28,32}⟩,⟨28,{4,7,17}⟩,⟨32,{3,33}⟩,⟨35,{10}⟩,⟨45,{27}⟩,⟨65,{13,20}⟩,⟨72,{6,21}⟩,⟨78,{19}⟩,⟨85,{8,12}⟩,⟨93,{29}⟩,⟨97,{31}⟩,⟨122,{11,18}⟩,⟨128,{5,26}⟩,⟨133,{16}⟩]),
    (60,138,[⟨0,{28,32}⟩,⟨28,{4,7,17}⟩,⟨32,{3,33}⟩,⟨35,{10}⟩,⟨45,{27}⟩,⟨65,{13,20}⟩,⟨72,{6,21}⟩,⟨78,{19}⟩,⟨85,{8,12}⟩,⟨93,{29}⟩,⟨97,{31}⟩,⟨122,{14,15}⟩,⟨128,{9,22}⟩,⟨136,{1,2,11}⟩,⟨137,{25}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{16,25}⟩,⟨75,{5,14}⟩,⟨80,{21}⟩,⟨89,{10,12,17}⟩,⟨99,{3,7}⟩,⟨101,{1,32}⟩,⟨102,{4}⟩,⟨106,{28}⟩,⟨133,{6,26}⟩,⟨134,{13,15}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{16,25}⟩,⟨75,{5,14}⟩,⟨80,{21}⟩,⟨89,{10,12,17}⟩,⟨99,{3,7}⟩,⟨101,{1,32}⟩,⟨102,{4}⟩,⟨106,{28}⟩,⟨133,{9,23}⟩,⟨134,{6,22}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{16,25}⟩,⟨75,{5,14}⟩,⟨80,{21}⟩,⟨89,{10,12,17}⟩,⟨99,{3,7}⟩,⟨101,{1,32}⟩,⟨102,{4}⟩,⟨106,{28}⟩,⟨133,{9,23}⟩,⟨134,{13,15}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{4,22}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{11,15}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{4,7,15}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{12,14}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{3,9,14}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{3,11,12}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{4,10,12}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{3,4,7,12}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{7,9,10}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{5,34}⟩,⟨109,{26}⟩,⟨135,{3,4,9,10}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{17,24}⟩,⟨75,{6,13}⟩,⟨81,{23}⟩,⟨88,{16,21}⟩,⟨104,{14,25}⟩,⟨109,{9,12}⟩,⟨118,{3,20}⟩,⟨121,{15}⟩,⟨129,{7,18}⟩,⟨136,{22}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{37}⟩,⟨135,{6,17}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{37}⟩,⟨135,{7,16}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{37}⟩,⟨135,{3,4,16}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{37}⟩,⟨135,{3,6,14}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{37}⟩,⟨135,{3,7,13}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{37}⟩,⟨135,{4,6,13}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{37}⟩,⟨135,{11,12}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{37}⟩,⟨135,{4,7,12}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{15,22}⟩,⟨132,{3,12}⟩,⟨135,{26}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{15,22}⟩,⟨132,{3,12}⟩,⟨135,{4,6,16}⟩]),
    (60,138,[⟨0,{29,31}⟩,⟨29,{2,27}⟩,⟨31,{33}⟩,⟨56,{8,19}⟩,⟨64,{20,21}⟩,⟨75,{9,10}⟩,⟨84,{1,28}⟩,⟨85,{32}⟩,⟨112,{5,23}⟩,⟨117,{15,22}⟩,⟨132,{3,12}⟩,⟨135,{6,7,13}⟩]),
    (61,166,[⟨0,{30,31}⟩,⟨30,{1,29}⟩,⟨31,{32}⟩,⟨59,{4,9,16}⟩,⟨63,{5,12,19}⟩,⟨68,{14}⟩,⟨75,{28}⟩,⟨82,{33}⟩,⟨103,{10,18}⟩,⟨113,{2,8}⟩,⟨115,{35}⟩,⟨121,{26}⟩,⟨147,{3,23}⟩,⟨150,{38}⟩]),
    (61,166,[⟨0,{30,31}⟩,⟨30,{1,29}⟩,⟨31,{32}⟩,⟨59,{4,9,16}⟩,⟨63,{5,12,19}⟩,⟨68,{14}⟩,⟨75,{28}⟩,⟨82,{33}⟩,⟨103,{10,18}⟩,⟨113,{2,8}⟩,⟨115,{35}⟩,⟨121,{26}⟩,⟨147,{3,23}⟩,⟨150,{13,25}⟩,⟨163,{6,7}⟩]),
    (61,166,[⟨0,{30,31}⟩,⟨30,{1,29}⟩,⟨31,{32}⟩,⟨59,{4,9,16}⟩,⟨63,{5,12,19}⟩,⟨68,{14}⟩,⟨75,{28}⟩,⟨82,{33}⟩,⟨103,{10,18}⟩,⟨113,{2,8}⟩,⟨115,{35}⟩,⟨121,{26}⟩,⟨147,{3,23}⟩,⟨150,{17,21}⟩])
  ]

theorem all_layout_cases : layoutCases.all
    (fun c => rejectLayout c.1 c.2.1 c.2.2) = true := by decide +kernel

theorem layout_case_impossible {n H : Nat} {trace : List Batch}
    (h : (n,H,trace) ∈ layoutCases) : ¬ ∃ tiles, GridPacking n H tiles ∧ Realizes tiles trace :=
  rejectLayout_sound (List.all_eq_true.mp all_layout_cases (n,H,trace) h)

#print axioms rejectLayout_sound
#print axioms rejectLayout_of_le
#print axioms rejected_prefix_impossible
#print axioms all_layout_cases
#print axioms layout_case_impossible
end A350417.Event

