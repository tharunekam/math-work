prelude
import SimpleSteiner
import Init.Data.List.Nat.Pairwise

/-! A three-family partial Steiner system on the four-dimensional ternary vector space.
Any map of its prescribed triples into a Steiner system has its entire image in one
triangle hull. No ambient translation action is assumed. -/

namespace RankFourDiagram
open SimpleSteiner

/-- Add four trits without carries. The units trit is coordinate zero. -/
private def addTrits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y => (x % 3 + y % 3) % 3 + 3 * addTrits n (x / 3) (y / 3)

def translate (t v : Fin 81) : Fin 81 :=
  ⟨addTrits 4 t.val v.val % 81, Nat.mod_lt _ (by decide)⟩

variable {α : Type} {S : System α} {p : Fin 81 → α}

/-- One equation for each of the 81 translates of each of the three base triples. -/
structure Prescribed (S : System α) (p : Fin 81 → α) : Prop where
  a (t : Fin 81) : S.join (p t) (p (translate t 32)) = p (translate t 21)
  b (t : Fin 81) : S.join (p t) (p (translate t 47)) = p (translate t 19)
  c (t : Fin 81) : S.join (p t) (p (translate t 36)) = p (translate t 35)

private theorem lastPoint {a b c x y z : α} (h : S.join x y = z)
    (hx : Hull S a b c x) (hy : Hull S a b c y) : Hull S a b c z :=
  h ▸ Hull.join hx hy

private theorem middlePoint {a b c x y z : α} (h : S.join x y = z)
    (hx : Hull S a b c x) (hz : Hull S a b c z) : Hull S a b c y :=
  lastPoint (by rw [← h, S.inv]) hx hz

private theorem firstPoint {a b c x y z : α} (h : S.join x y = z)
    (hy : Hull S a b c y) (hz : Hull S a b c z) : Hull S a b c x :=
  middlePoint ((S.comm y x).trans h) hy hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
/-- The hull of 14, 5, 54 contains all 81 labels, even when p is not injective. -/
theorem all_mem_hull (d : Prescribed S p) :
    ∀ i : Fin 81, Hull S (p 14) (p 5) (p 54) (p i) := by
  let H := fun i : Fin 81 => Hull S (p 14) (p 5) (p 54) (p i)
  have h14 : H 14 := .first
  have h5 : H 5 := .second
  have h54 : H 54 := .third
  have h75 : H 75 := lastPoint (d.a 54) h54 h5
  have h67 : H 67 := lastPoint (d.b 75) h75 h14
  have h31 : H 31 := firstPoint (d.c 31) h67 h54
  have h3 : H 3 := lastPoint (d.b 14) h14 h31
  have h50 : H 50 := lastPoint (d.b 31) h31 h75
  have h20 : H 20 := lastPoint (d.c 75) h75 h3
  have h59 : H 59 := lastPoint (d.b 67) h67 h3
  have h37 : H 37 := lastPoint (d.c 14) h14 h50
  have h39 : H 39 := lastPoint (d.b 50) h50 h67
  have h22 : H 22 := lastPoint (d.b 3) h3 h50
  have h49 : H 49 := middlePoint (d.a 20) h20 h14
  have h73 : H 73 := lastPoint (d.b 54) h54 h20
  have h1 : H 1 := lastPoint (d.c 59) h59 h14
  have h29 : H 29 := lastPoint (d.b 37) h37 h54
  have h66 : H 66 := middlePoint (d.a 37) h37 h31
  have h9 : H 9 := lastPoint (d.b 20) h20 h37
  have h65 : H 65 := lastPoint (d.c 39) h39 h75
  have h45 : H 45 := lastPoint (d.c 22) h22 h31
  have h21 : H 21 := lastPoint (d.b 5) h5 h49
  have h69 : H 69 := lastPoint (d.c 37) h37 h73
  have h33 : H 33 := lastPoint (d.c 1) h1 h37
  have h30 : H 30 := middlePoint (d.a 1) h1 h22
  have h24 : H 24 := lastPoint (d.c 73) h73 h1
  have h58 : H 58 := middlePoint (d.a 29) h29 h50
  have h52 : H 52 := lastPoint (d.c 20) h20 h29
  have h41 : H 41 := lastPoint (d.b 49) h49 h66
  have h8 : H 8 := lastPoint (d.c 54) h54 h9
  have h16 : H 16 := lastPoint (d.c 65) h65 h20
  have h13 : H 13 := middlePoint (d.a 65) h65 h59
  have h61 : H 61 := lastPoint (d.c 29) h29 h65
  have h80 : H 80 := lastPoint (d.c 45) h45 h54
  have h77 : H 77 := middlePoint (d.a 45) h45 h39
  have h44 : H 44 := lastPoint (d.c 9) h9 h45
  have h11 : H 11 := lastPoint (d.c 66) h66 h21
  have h26 : H 26 := middlePoint (d.a 75) h75 h69
  have h71 : H 71 := middlePoint (d.a 39) h39 h33
  have h56 : H 56 := middlePoint (d.a 33) h33 h45
  have h47 : H 47 := lastPoint (d.c 21) h21 h30
  have h35 : H 35 := middlePoint (d.a 3) h3 h24
  have h72 : H 72 := lastPoint (d.c 49) h49 h58
  have h60 : H 60 := middlePoint (d.a 31) h31 h52
  have h28 : H 28 := lastPoint (d.c 5) h5 h41
  have h43 : H 43 := middlePoint (d.a 14) h14 h8
  have h51 : H 51 := middlePoint (d.a 22) h22 h16
  have h36 : H 36 := middlePoint (d.a 16) h16 h1
  have h0 : H 0 := lastPoint (d.c 58) h58 h13
  have h15 : H 15 := middlePoint (d.a 67) h67 h61
  have h7 : H 7 := middlePoint (d.a 59) h59 h80
  have h19 : H 19 := middlePoint (d.a 80) h80 h65
  have h64 : H 64 := lastPoint (d.c 41) h41 h77
  have h79 : H 79 := middlePoint (d.a 50) h50 h44
  have h40 : H 40 := middlePoint (d.a 11) h11 h5
  have h34 : H 34 := middlePoint (d.a 5) h5 h26
  have h46 : H 46 := middlePoint (d.a 26) h26 h11
  have h25 : H 25 := middlePoint (d.a 77) h77 h71
  have h4 : H 4 := middlePoint (d.a 56) h56 h77
  have h10 : H 10 := middlePoint (d.a 71) h71 h56
  have h76 : H 76 := middlePoint (d.a 47) h47 h41
  have h70 : H 70 := middlePoint (d.a 41) h41 h35
  have h55 : H 55 := middlePoint (d.a 35) h35 h47
  have h23 : H 23 := middlePoint (d.a 72) h72 h66
  have h17 : H 17 := middlePoint (d.a 66) h66 h60
  have h2 : H 2 := middlePoint (d.a 60) h60 h72
  have h57 : H 57 := middlePoint (d.a 28) h28 h49
  have h78 : H 78 := middlePoint (d.a 49) h49 h43
  have h63 : H 63 := middlePoint (d.a 43) h43 h28
  have h62 : H 62 := middlePoint (d.a 30) h30 h51
  have h68 : H 68 := middlePoint (d.a 36) h36 h30
  have h74 : H 74 := middlePoint (d.a 51) h51 h36
  have h32 : H 32 := middlePoint (d.a 0) h0 h21
  have h53 : H 53 := middlePoint (d.a 21) h21 h15
  have h38 : H 38 := middlePoint (d.a 15) h15 h0
  have h42 : H 42 := middlePoint (d.a 13) h13 h7
  have h48 : H 48 := middlePoint (d.a 19) h19 h13
  have h27 : H 27 := middlePoint (d.a 7) h7 h19
  have h12 : H 12 := middlePoint (d.a 64) h64 h58
  have h6 : H 6 := middlePoint (d.a 58) h58 h79
  have h18 : H 18 := middlePoint (d.a 79) h79 h64
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨6, _⟩ => exact h6
  | ⟨7, _⟩ => exact h7
  | ⟨8, _⟩ => exact h8
  | ⟨9, _⟩ => exact h9
  | ⟨10, _⟩ => exact h10
  | ⟨11, _⟩ => exact h11
  | ⟨12, _⟩ => exact h12
  | ⟨13, _⟩ => exact h13
  | ⟨14, _⟩ => exact h14
  | ⟨15, _⟩ => exact h15
  | ⟨16, _⟩ => exact h16
  | ⟨17, _⟩ => exact h17
  | ⟨18, _⟩ => exact h18
  | ⟨19, _⟩ => exact h19
  | ⟨20, _⟩ => exact h20
  | ⟨21, _⟩ => exact h21
  | ⟨22, _⟩ => exact h22
  | ⟨23, _⟩ => exact h23
  | ⟨24, _⟩ => exact h24
  | ⟨25, _⟩ => exact h25
  | ⟨26, _⟩ => exact h26
  | ⟨27, _⟩ => exact h27
  | ⟨28, _⟩ => exact h28
  | ⟨29, _⟩ => exact h29
  | ⟨30, _⟩ => exact h30
  | ⟨31, _⟩ => exact h31
  | ⟨32, _⟩ => exact h32
  | ⟨33, _⟩ => exact h33
  | ⟨34, _⟩ => exact h34
  | ⟨35, _⟩ => exact h35
  | ⟨36, _⟩ => exact h36
  | ⟨37, _⟩ => exact h37
  | ⟨38, _⟩ => exact h38
  | ⟨39, _⟩ => exact h39
  | ⟨40, _⟩ => exact h40
  | ⟨41, _⟩ => exact h41
  | ⟨42, _⟩ => exact h42
  | ⟨43, _⟩ => exact h43
  | ⟨44, _⟩ => exact h44
  | ⟨45, _⟩ => exact h45
  | ⟨46, _⟩ => exact h46
  | ⟨47, _⟩ => exact h47
  | ⟨48, _⟩ => exact h48
  | ⟨49, _⟩ => exact h49
  | ⟨50, _⟩ => exact h50
  | ⟨51, _⟩ => exact h51
  | ⟨52, _⟩ => exact h52
  | ⟨53, _⟩ => exact h53
  | ⟨54, _⟩ => exact h54
  | ⟨55, _⟩ => exact h55
  | ⟨56, _⟩ => exact h56
  | ⟨57, _⟩ => exact h57
  | ⟨58, _⟩ => exact h58
  | ⟨59, _⟩ => exact h59
  | ⟨60, _⟩ => exact h60
  | ⟨61, _⟩ => exact h61
  | ⟨62, _⟩ => exact h62
  | ⟨63, _⟩ => exact h63
  | ⟨64, _⟩ => exact h64
  | ⟨65, _⟩ => exact h65
  | ⟨66, _⟩ => exact h66
  | ⟨67, _⟩ => exact h67
  | ⟨68, _⟩ => exact h68
  | ⟨69, _⟩ => exact h69
  | ⟨70, _⟩ => exact h70
  | ⟨71, _⟩ => exact h71
  | ⟨72, _⟩ => exact h72
  | ⟨73, _⟩ => exact h73
  | ⟨74, _⟩ => exact h74
  | ⟨75, _⟩ => exact h75
  | ⟨76, _⟩ => exact h76
  | ⟨77, _⟩ => exact h77
  | ⟨78, _⟩ => exact h78
  | ⟨79, _⟩ => exact h79
  | ⟨80, _⟩ => exact h80
  | ⟨n+81, hn⟩ => omega

/-- The same ordered seed is a triangle for every injective realization. -/
theorem seed_noncollinear (d : Prescribed S p) (inj : ∀ {i j}, p i = p j → i = j) :
    ¬ Line S (p 14) (p 5) (p 54) := by
  have line75 : S.join (p 5) (p 54) = p 75 := (S.comm _ _).trans (d.a 54)
  rintro (h | h | h)
  · exact (by decide : (54 : Fin 81) ≠ 14) (inj h)
  · exact (by decide : (54 : Fin 81) ≠ 5) (inj h)
  · have line14 : S.join (p 5) (p 54) = p 14 := by
      rw [h, S.comm (p 14) (p 5), S.inv]
    exact (by decide : (75 : Fin 81) ≠ 14) (inj (line75.symm.trans line14))

/-- For an injective labelling, any list covering this hull has length at least 81. -/
theorem cover_length (d : Prescribed S p) (inj : ∀ {i j}, p i = p j → i = j)
    (xs : List α) (covers : ∀ x, Hull S (p 14) (p 5) (p 54) x → x ∈ xs) :
    81 ≤ xs.length := by
  have distinct : ((List.finRange 81).map p).Nodup :=
    List.pairwise_map.2 ((List.nodup_finRange 81).imp (fun h e => h (inj e)))
  have sub : (List.finRange 81).map p ⊆ xs := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact covers _ (all_mem_hull d i)
  simpa only [List.length_map, List.length_finRange] using distinct.length_le_of_subset sub

theorem no_cover_of_length_27 (d : Prescribed S p) (inj : ∀ {i j}, p i = p j → i = j)
    (xs : List α) (size : xs.length = 27) :
    ¬ (∀ x, Hull S (p 14) (p 5) (p 54) x → x ∈ xs) := by
  intro covers
  have bound := cover_length d inj xs covers
  omega

/-- No injective realization exists if every noncollinear hull has a 27-element cover. -/
theorem excludes_uniform_27 (d : Prescribed S p) (inj : ∀ {i j}, p i = p j → i = j)
    (planes : ∀ a b c, a ≠ b → ¬ Line S a b c →
      ∃ xs : List α, xs.length = 27 ∧ ∀ x, Hull S a b c x → x ∈ xs) : False := by
  have distinct : p 14 ≠ p 5 := fun h => (by decide : (14 : Fin 81) ≠ 5) (inj h)
  obtain ⟨xs, hn, covers⟩ := planes _ _ _ distinct (seed_noncollinear d inj)
  exact no_cover_of_length_27 d inj xs hn covers

#print axioms all_mem_hull
#print axioms seed_noncollinear
#print axioms cover_length
#print axioms no_cover_of_length_27
#print axioms excludes_uniform_27
end RankFourDiagram
