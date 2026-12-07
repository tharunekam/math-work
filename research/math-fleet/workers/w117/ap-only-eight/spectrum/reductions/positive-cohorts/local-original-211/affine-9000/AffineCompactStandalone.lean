import Std

namespace Green17Bridge

/-- A literal is satisfied when its cell agrees with its Boolean polarity. -/
abbrev Literal (α : Type) := α × Bool
abbrev CNF.Clause (α : Type) := List (Literal α)

structure CNF (α : Type) where
  clauses : Array (CNF.Clause α)

namespace CNF

def Clause.eval (f : α → Bool) (c : Clause α) : Bool :=
  c.any fun l => f l.1 == l.2

@[simp] theorem Clause.eval_nil (f : α → Bool) : Clause.eval f [] = false := rfl

@[simp] theorem Clause.eval_cons (f : α → Bool) (l : Literal α) (c : Clause α) :
    Clause.eval f (l :: c) = (f l.1 == l.2 || Clause.eval f c) := rfl

def eval (f : α → Bool) (F : CNF α) : Bool := F.clauses.all fun c => c.eval f

def Unsat (F : CNF α) : Prop := ∀ f, F.eval f = false

end CNF


def apClause (m : Nat) (pol : Bool) (a d : Nat) : CNF.Clause Nat :=
  (List.range (m + 1)).map fun t => (a + t * d, pol)

def apClauses (m : Nat) (pol : Bool) : List (CNF.Clause Nat) :=
  (List.range (277 / m)).flatMap fun j =>
    (List.range (278 - m * (j + 1))).map fun a => apClause m pol a (j + 1)

def pairClause (d : Nat) : CNF.Clause Nat :=
  [(278 - 2 * d, false), (278 - d, false)]

def pairClauses : List (CNF.Clause Nat) :=
  (List.range 139).map fun j => pairClause (j + 1)

def witnessClause : CNF.Clause Nat :=
  (List.range 15).map fun j => (261 + j, true)

def counterexampleCNF : CNF Nat :=
  ⟨(apClauses 2 false ++ (apClauses 16 true ++ (pairClauses ++
    [[(277, false)], [(276, false)], witnessClause]))).toArray⟩

namespace RUP

abbrev Clause := CNF.Clause Nat
abbrev DB := Array Clause
abbrev Step := Clause × List Nat

/-- Identifiers start at 1, as in DIMACS. Accumulated literals are known false. -/
def propagate (db : DB) (falsified : Clause) : List Nat → Bool
  | [] => false
  | 0 :: _ => false
  | (i + 1) :: hints =>
    match db[i]? with
    | none => false
    | some c =>
      match c.filter (fun l => !falsified.contains l) with
      | [] => true
      | [l] => propagate db ((l.1, !l.2) :: falsified) hints
      | _ => false


end RUP
end Green17Bridge


set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace W117AffineProjection
open Green17Bridge

private theorem apMem (m : Nat) (b : Bool) (a d : Nat) (hd : 0 < d)
    (fitD : d ≤ 277 / m) (fitA : a < 278 - m*d) :
    apClause m b a d ∈ apClauses m b := by
  have eqd : d - 1 + 1 = d := by omega
  apply List.mem_flatMap.mpr
  refine ⟨d-1, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  exact ⟨a, List.mem_range.mpr (by simpa only [eqd] using fitA), by simp only [eqd]⟩

private theorem pairMem (d : Nat) (lo : 0 < d) (hi : d ≤ 139) :
    pairClause d ∈ pairClauses := by
  have eqd : d - 1 + 1 = d := by omega
  exact List.mem_map.mpr ⟨d-1, List.mem_range.mpr (by omega), by simp only [eqd]⟩

inductive Origin where
  | red (start step : Nat)
  | blue (start step : Nat)
  | pair (step : Nat)
  | last
  | previous
  | witness
def Origin.clause : Origin → CNF.Clause Nat
  | .red a d => apClause 2 false a d
  | .blue a d => apClause 16 true a d
  | .pair d => pairClause d
  | .last => [(277,false)]
  | .previous => [(276,false)]
  | .witness => witnessClause
def Origin.valid : Origin → Bool
  | .red a d => decide (0 < d ∧ d ≤ 277 / 2 ∧ a < 278 - 2*d)
  | .blue a d => decide (0 < d ∧ d ≤ 277 / 16 ∧ a < 278 - 16*d)
  | .pair d => decide (0 < d ∧ d ≤ 139)
  | _ => true
private theorem originModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (o : Origin) (hv : o.valid = true) : o.clause.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  cases o with
  | red a d =>
    have h : 0 < d ∧ d ≤ 277 / 2 ∧ a < 278 - 2*d := of_decide_eq_true hv
    exact hf _ (List.mem_append_left _ (apMem 2 false a d h.1 h.2.1 h.2.2))
  | blue a d =>
    have h : 0 < d ∧ d ≤ 277 / 16 ∧ a < 278 - 16*d := of_decide_eq_true hv
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true a d h.1 h.2.1 h.2.2)))
  | pair d =>
    have h : 0 < d ∧ d ≤ 139 := of_decide_eq_true hv
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem d h.1 h.2))))
  | last =>
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp [Origin.clause]))))
  | previous =>
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp [Origin.clause]))))
  | witness =>
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp [Origin.clause]))))
def origins : List Origin := [
  .red 148 1,
  .red 175 1,
  .red 224 1,
  .red 82 3,
  .red 232 3,
  .red 156 4,
  .red 161 7,
  .red 177 7,
  .red 181 7,
  .red 60 8,
  .red 68 8,
  .red 148 8,
  .red 183 8,
  .red 118 9,
  .red 138 9,
  .red 166 9,
  .red 177 9,
  .red 198 9,
  .red 108 10,
  .red 175 10,
  .red 138 11,
  .red 154 11,
  .red 166 11,
  .red 177 11,
  .red 223 11,
  .red 237 11,
  .red 115 12,
  .red 82 13,
  .red 134 13,
  .red 151 13,
  .red 162 13,
  .red 164 13,
  .red 165 13,
  .red 210 13,
  .red 213 13,
  .red 222 13,
  .red 235 13,
  .red 161 14,
  .red 163 14,
  .red 198 14,
  .red 70 15,
  .red 105 15,
  .red 145 15,
  .red 160 15,
  .red 195 15,
  .red 245 15,
  .red 120 16,
  .red 243 16,
  .red 51 17,
  .red 143 17,
  .red 158 17,
  .red 161 17,
  .red 175 17,
  .red 178 17,
  .red 222 17,
  .red 67 18,
  .red 100 18,
  .red 138 19,
  .red 172 19,
  .red 155 20,
  .red 156 20,
  .red 155 22,
  .red 204 22,
  .red 212 22,
  .red 62 23,
  .red 122 23,
  .red 200 23,
  .red 85 25,
  .red 209 25,
  .red 112 26,
  .red 135 26,
  .red 160 26,
  .red 223 26,
  .red 95 27,
  .red 134 27,
  .red 138 27,
  .red 205 27,
  .red 147 28,
  .red 160 28,
  .red 134 29,
  .red 177 29,
  .red 178 29,
  .red 135 30,
  .red 186 30,
  .red 164 31,
  .red 184 32,
  .red 195 32,
  .red 144 33,
  .red 159 33,
  .red 166 33,
  .red 193 33,
  .red 195 33,
  .red 82 34,
  .red 116 34,
  .red 127 34,
  .red 141 34,
  .red 170 34,
  .red 82 35,
  .red 122 35,
  .red 125 35,
  .red 175 35,
  .red 191 35,
  .red 46 36,
  .red 176 36,
  .red 187 36,
  .red 138 37,
  .red 155 37,
  .red 100 38,
  .red 150 38,
  .red 76 39,
  .red 138 39,
  .red 151 39,
  .red 183 39,
  .red 149 40,
  .red 143 41,
  .red 149 41,
  .red 150 41,
  .red 169 41,
  .red 177 41,
  .red 76 42,
  .red 93 42,
  .red 118 42,
  .red 102 44,
  .red 85 45,
  .red 145 45,
  .red 68 46,
  .red 103 46,
  .red 118 46,
  .red 131 46,
  .red 144 46,
  .red 152 47,
  .red 113 48,
  .red 152 48,
  .red 161 49,
  .red 163 49,
  .red 177 49,
  .red 68 50,
  .red 159 50,
  .red 120 51,
  .red 124 51,
  .red 130 51,
  .red 137 51,
  .red 144 51,
  .red 171 52,
  .red 82 53,
  .red 129 53,
  .red 142 53,
  .red 85 55,
  .red 135 55,
  .red 136 55,
  .red 134 56,
  .red 149 56,
  .red 132 58,
  .red 31 59,
  .red 68 59,
  .red 57 60,
  .red 75 60,
  .red 139 60,
  .red 68 61,
  .red 88 62,
  .red 135 62,
  .red 135 63,
  .red 120 64,
  .red 131 64,
  .red 96 65,
  .red 118 65,
  .red 145 65,
  .red 94 66,
  .red 129 66,
  .red 57 67,
  .red 127 67,
  .red 76 68,
  .red 85 68,
  .red 88 68,
  .red 96 68,
  .red 123 68,
  .red 11 69,
  .red 121 69,
  .red 106 70,
  .red 57 71,
  .red 117 71,
  .red 57 73,
  .red 80 73,
  .red 102 73,
  .red 32 76,
  .red 74 76,
  .red 107 77,
  .red 81 79,
  .red 90 79,
  .red 69 80,
  .red 88 80,
  .red 84 81,
  .red 95 82,
  .red 105 85,
  .red 67 86,
  .red 76 86,
  .red 89 86,
  .red 85 87,
  .red 85 88,
  .red 68 90,
  .red 18 97,
  .red 50 99,
  .red 59 101,
  .red 4 111,
  .red 37 112,
  .blue 136 2,
  .blue 143 2,
  .blue 145 2,
  .blue 136 3,
  .blue 93 4,
  .blue 116 4,
  .blue 120 4,
  .blue 170 4,
  .blue 174 4,
  .blue 133 5,
  .blue 100 6,
  .blue 144 6,
  .blue 150 6,
  .blue 75 7,
  .blue 106 7,
  .blue 129 7,
  .blue 85 8,
  .blue 88 8,
  .blue 93 8,
  .blue 96 8,
  .blue 123 8,
  .blue 51 11,
  .blue 59 11,
  .blue 84 11,
  .blue 68 13,
  .blue 4 14,
  .pair 15,
  .pair 19,
  .pair 30,
  .pair 32,
  .pair 51,
  .pair 52,
  .pair 55,
  .pair 66,
  .pair 68,
  .pair 70,
  .pair 79,
  .pair 87,
  .previous
]
def sourceRows : List (CNF.Clause Nat) := origins.map Origin.clause
private theorem allOriginsValid : origins.all Origin.valid = true := by decide +kernel
private theorem sourceModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ sourceRows, c.eval f = true := by
  intro c hc
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hc
  exact originModels f hf o (List.all_eq_true.mp allOriginsValid o ho)

open Green17Bridge.RUP

private def allSat (f : Nat → Bool) (db : DB) : Prop :=
  ∀ c ∈ db, c.eval f = true

private def allFalse (f : Nat → Bool) (ls : Clause) : Prop :=
  ∀ l ∈ ls, f l.1 ≠ l.2

private theorem opposition (v b : Bool) (h : v = b) : v ≠ !b := by
  subst v
  cases b <;> decide

private theorem propagate_false (f : Nat → Bool) (db : DB) (hdb : allSat f db)
    (args : Clause) (hargs : allFalse f args) (hs : List Nat)
    (hok : propagate db args hs = true) : False := by
  induction hs generalizing args with
  | nil => simp [propagate] at hok
  | cons id hs ih =>
    cases id with
    | zero => simp [propagate] at hok
    | succ i =>
      cases he : db[i]? with
      | none => simp [propagate, he] at hok
      | some c =>
        have hc : c ∈ db := Array.mem_of_getElem? he
        obtain ⟨l, hl, hval⟩ := List.any_eq_true.mp (hdb c hc)
        have hv : f l.1 = l.2 := beq_iff_eq.mp hval
        have ha : l ∉ args := fun h => hargs l h hv
        have hm : l ∈ c.filter (fun x => !args.contains x) :=
          List.mem_filter.mpr ⟨hl, by simpa using ha⟩
        cases hrem : c.filter (fun x => !args.contains x) with
        | nil => rw [hrem] at hm
                 cases hm
        | cons x xs =>
          cases xs with
          | nil =>
            have heq : l = x := by rw [hrem] at hm; simpa using hm
            subst x
            apply ih ((l.1, !l.2) :: args) _ (by simpa only [propagate, he, hrem] using hok)
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact opposition _ _ hv
            · exact hargs y hy
          | cons x xs => simp only [propagate, he, hrem, Bool.false_eq_true] at hok

private theorem justified (f : Nat → Bool) (db : DB) (hdb : allSat f db)
    (c : Clause) (hs : List Nat) (hok : propagate db c hs = true) : c.eval f = true := by
  apply List.any_eq_true.mpr
  apply Classical.byContradiction
  intro hn
  apply propagate_false f db hdb c _ hs hok
  intro l hl he
  exact hn ⟨l, hl, by simp [he]⟩


def checkAdditions (db : DB) : List Step → Bool
  | [] => true
  | (c, hs) :: rest => propagate db c hs && checkAdditions (db.push c) rest

private theorem checkAdditions_sound (f : Nat → Bool) (db : DB) (hdb : allSat f db)
    (steps : List Step) (ok : checkAdditions db steps = true) : ∀ s ∈ steps, s.1.eval f = true := by
  induction steps generalizing db with
  | nil => simp
  | cons st rest ih =>
    obtain ⟨row, hints⟩ := st
    obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp ok
    have hr := justified f db hdb row hints hp
    have hext : allSat f (db.push row) := by
      intro c hc
      rcases Array.mem_push.mp hc with prev | rfl
      · exact hdb c prev
      · exact hr
    intro s hs
    rcases List.mem_cons.mp hs with rfl | htail
    · exact hr
    · exact ih (db.push row) hext ht s htail

def additions : List Step := [
  ([(160,false),(145,true),(147,true),(149,true),(151,true),(153,true),(155,true),(157,true),(159,true),(161,true),(163,true),(165,true),(167,true),(169,true),(171,true),(173,true),(175,true)], [207,208,50]),
  ([(120,true),(124,true),(128,true),(132,true),(136,true),(138,true),(140,true),(142,true),(144,true),(146,true),(148,true),(152,true),(154,true),(156,true),(158,true),(160,true),(162,true),(164,true),(166,true),(168,true),(172,true),(176,true),(180,true)], [211,212,94,206]),
  ([(204,false),(174,true),(178,true),(182,true),(186,true),(190,true),(194,true),(198,true),(202,true),(206,true),(210,true),(214,true),(218,true),(222,true),(226,true),(230,true),(234,true)], [213,214,97]),
  ([(195,false),(150,true),(156,true),(162,true),(168,true),(174,true),(180,true),(186,true),(192,true),(198,true),(204,true),(210,true),(216,true),(222,true),(228,true),(234,true),(240,true)], [217,218,143]),
  ([(93,true),(97,true),(101,true),(105,true),(109,true),(113,true),(117,true),(121,true),(125,true),(129,true),(133,true),(137,true),(141,true),(145,true),(149,true),(157,true),(165,true),(173,true),(181,true),(189,true),(197,true),(205,true),(213,true)], [222,224,173,210]),
  ([(156,false),(96,true),(104,true),(112,true),(120,true),(128,true),(136,true),(144,true),(152,true),(160,true),(168,true),(176,true),(184,true),(192,true),(200,true),(208,true),(216,true)], [223,225,174]),
  ([(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(11,false)], [112,66,189,183,80,99,107,29,177,245]),
  ([(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(31,false)], [112,66,189,183,80,99,107,29,154,245]),
  ([(261,false),(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(37,false)], [112,66,189,183,80,99,107,29,205,245]),
  ([(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(50,false)], [112,66,189,183,80,99,107,29,202,245]),
  ([(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(69,false)], [112,66,189,183,80,99,107,29,190,245]),
  ([(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(95,false)], [112,66,189,183,80,99,107,29,74,245]),
  ([(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(149,true)], [112,66,189,183,80,99,107,29,245]),
  ([(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(148,false),(192,false),(159,true),(160,false),(150,false)], [112,66,189,183,80,99,107,29,1,245]),
  ([(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(189,false)], [112,66,189,183,80,99,107,29,114,245]),
  ([(261,false),(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(205,false)], [112,66,189,183,80,99,107,29,152,245]),
  ([(248,false),(229,false),(165,true),(175,true),(190,false),(226,false),(122,false),(168,false),(134,false),(90,false),(171,true),(80,false),(161,true),(167,true),(173,true),(192,false),(159,true),(160,false),(231,false)], [112,66,189,183,80,99,107,29,116,245]),
  ([(261,false),(248,false),(241,true),(259,false),(205,true),(211,true),(220,true),(226,false),(157,true),(169,true),(175,false),(97,true),(121,true),(133,true),(109,true),(85,false),(195,false),(148,true),(156,true),(180,true),(188,false),(206,true),(209,false),(239,false),(106,true),(160,false),(101,true),(161,false),(135,false),(177,false)], [234,233,63,237,140,197,199,20,60,85,87,92,164,169,9,31,109,181,53,69,96,138,35,142,43,44,79,100,7,38,52,75,95,132,134,165,68,71,83,145,157,161,162,2,17,23,24,50,121,248,113,220,42,139,249,221,21,127,47,219]),
  ([(261,false),(248,false),(250,true),(259,false),(208,true),(211,true),(226,false),(169,true),(175,false),(133,true),(85,false),(195,false),(148,true),(156,true),(180,true),(188,true),(212,false),(160,false),(118,false),(92,true),(100,false),(67,false),(88,false),(162,true),(225,false),(256,false),(184,false),(239,false)], [244,37,232,26,233,63,91,102,237,198,199,20,92,40,54,106,135,239,72,100,168,203,122,166,41,57,56,160,191,3,45,64,86,115,163,187,35,55,188,195,248,51,89,215,230,78,126,228]),
  ([(261,false),(248,false),(259,false),(205,true),(214,true),(226,false),(175,false),(85,false),(195,false),(132,true),(148,true),(156,true),(180,true),(212,false),(106,true),(115,false),(76,false),(82,false),(127,false),(73,true),(118,false),(184,false),(68,false),(108,false)], [140,184,124,198,85,87,92,147,148,104,106,239,201,204,110,172,196,4,27,95,171,14,103,120,166,16,86,163,10,11,49,137,155,200,19,28,65,185,246,98,133,227,93,186,231]),
  ([(275,false),(259,false),(246,false),(245,false),(211,true),(219,true),(223,false),(177,false),(232,false),(195,true),(210,false),(191,false),(179,true),(194,true),(199,false),(164,false),(165,false),(57,false),(138,false),(156,false)], [48,46,67,73,105,144,238,129,193,77,88,101,134,167,240,8,39,59,117,150,176,243,13,62,90,131,158,242,30,32,128,175,33,192,156,170,180,70,76,111,241,6,12,15,250,22,58,61,108,179,236,216,229,141,182,5,209,226,118]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(68,false)], [235,25,119,136,81,84,18,34,82,36,146,159,247]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(146,false),(102,false)], [235,25,119,136,81,84,18,34,82,36,146,123,247]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(105,false)], [235,25,119,136,81,84,18,34,82,36,146,194,247]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(121,false)], [235,25,119,136,81,84,18,34,82,36,146,178,247]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(132,false)], [235,25,119,136,81,84,18,34,82,36,146,153,247]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(134,false)], [235,25,119,136,81,84,18,34,82,36,146,151,247]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(135,false)], [235,25,119,136,81,84,18,34,82,36,146,149,247]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(144,false)], [235,25,119,136,81,84,18,34,82,36,146,130,247]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(145,false)], [235,25,119,136,81,84,18,34,82,36,146,125,247]),
  ([(275,false),(259,false),(246,false),(245,false),(223,false),(177,false),(230,true),(235,false),(216,false),(202,true),(207,false),(194,true),(236,false),(248,false),(174,true),(204,false),(129,false),(190,true)], [235,25,119,136,81,84,18,34,82,36,146,247])
]

private theorem verified : checkAdditions sourceRows.toArray additions = true := by decide +kernel

theorem all_source_consequences (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ s ∈ additions, s.1.eval f = true := by
  apply checkAdditions_sound f sourceRows.toArray _ additions verified
  intro c hc
  exact sourceModels f hf c (by simpa using hc)

end W117AffineProjection
#print axioms W117AffineProjection.all_source_consequences
