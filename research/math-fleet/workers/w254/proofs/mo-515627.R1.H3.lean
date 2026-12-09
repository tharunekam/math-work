import OMAReductions.R_mo_515627_R1

/-!
The endpoint-pinning and cycle-shift method is due to @RGerhardt-Pressmind. This file verifies its full uniform real-register implementation, including arbitrary oracle ties.
-/

namespace W254

universe u v u' v'
variable {I : Type u} {S : Type v}

/-- A trace of exactly `ticks` legal instruction fetches and transitions. -/
inductive Steps (prog : List I) (pc : S → Nat) (step : I → S → S) : Nat → S → S → Prop where
  | zero (s : S) : Steps prog pc step 0 s s
  | more {k : Nat} {s t : S} {c : I} (fetch : prog[pc s]? = some c)
      (rest : Steps prog pc step k (step c s) t) : Steps prog pc step (k+1) s t

/-- Bounded execution, returning the state at the first failed fetch. -/
def evaluate (prog : List I) (pc : S → Nat) (step : I → S → S) : Nat → S → S
  | 0, s => s
  | k+1, s => match prog[pc s]? with
    | none => s
    | some c => evaluate prog pc step k (step c s)

variable {prog : List I} {pc : S → Nat} {step : I → S → S}

theorem Steps.single {s : S} {c : I} (h : prog[pc s]? = some c) :
    Steps prog pc step 1 s (step c s) := .more h (.zero _)

theorem Steps.trans {a b : Nat} {s t u : S} (first : Steps prog pc step a s t)
    (next : Steps prog pc step b t u) : Steps prog pc step (a+b) s u := by
  induction first with
  | zero => simpa using next
  | more hit _ ih => simpa only [Nat.succ_add] using Steps.more hit (ih next)

theorem Steps.eval_add {k : Nat} {s t : S} (h : Steps prog pc step k s t) (extra : Nat) :
    evaluate prog pc step (k+extra) s = evaluate prog pc step extra t := by
  induction h with
  | zero => simp
  | more hit _ ih => simpa only [Nat.succ_add,evaluate,hit] using ih

theorem eval_halted {s : S} (h : prog[pc s]? = none) (k : Nat) :
    evaluate prog pc step k s = s := by
  cases k with
  | zero => rfl
  | succ => simp [evaluate,h]

theorem Steps.eval_halted {k fuel : Nat} {s t : S} (h : Steps prog pc step k s t)
    (budget : k ≤ fuel) (halt : prog[pc t]? = none) : evaluate prog pc step fuel s = t := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le budget
  exact (h.eval_add extra).trans (W254.eval_halted halt extra)

/-- The sum of the costs of iterations 0 up to n−1. -/
def ticksThrough (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ticksThrough cost n+cost n

theorem Steps.chain (state : Nat → S) (cost : Nat → Nat) (n : Nat)
    (iteration : ∀ i, i < n → Steps prog pc step (cost i) (state i) (state (i+1))) :
    Steps prog pc step (ticksThrough cost n) (state 0) (state n) := by
  induction n with
  | zero => exact .zero _
  | succ n ih =>
    exact (ih (fun i hi => iteration i (Nat.lt_trans hi (Nat.lt_succ_self n)))).trans
      (iteration n (Nat.lt_succ_self n))

theorem ticksThrough_le_mul (cost : Nat → Nat) (n bound : Nat) (h : ∀ i, i < n → cost i ≤ bound) :
    ticksThrough cost n ≤ n*bound := by
  induction n with
  | zero => simp [ticksThrough]
  | succ n ih =>
    rw [ticksThrough,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self n))

/-- Code at an absolute address is a contiguous slice of the surrounding program. -/
def FitsAt (prog : List I) (base : Nat) (block : List I) : Prop :=
  ∃ pre post : List I, pre.length=base ∧ prog=pre++(block++post)

theorem FitsAt.append (pre block post : List I) :
    FitsAt (pre++(block++post)) pre.length block := ⟨pre,post,rfl,rfl⟩

theorem FitsAt.whole (prog : List I) : FitsAt prog 0 prog := ⟨[],[],rfl,by simp⟩

theorem FitsAt.left {base : Nat} {a b : List I} (h : FitsAt prog base (a++b)) :
    FitsAt prog base a := by
  obtain ⟨pre,post,hpre,hprog⟩ := h
  exact ⟨pre,b++post,hpre,by simpa only [List.append_assoc] using hprog⟩

theorem FitsAt.right {base : Nat} {a b : List I} (h : FitsAt prog base (a++b)) :
    FitsAt prog (base+a.length) b := by
  obtain ⟨pre,post,hpre,hprog⟩ := h
  exact ⟨pre++a,post,by simp only [List.length_append,hpre],by simpa only [List.append_assoc] using hprog⟩

theorem FitsAt.fetch {base i : Nat} {block : List I} {c : I} (h : FitsAt prog base block)
    (hit : block[i]?=some c) : prog[base+i]?=some c := by
  obtain ⟨pre,post,rfl,rfl⟩ := h
  have hi : i < block.length := by
    by_cases good : i < block.length
    · exact good
    · have absent : block[i]?=none := List.getElem?_eq_none (by omega)
      rw [hit] at absent
      cases absent
  rw [List.getElem?_append_right (l₁:=pre) (l₂:=block++post) (i:=pre.length+i) (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,
    List.getElem?_append_left hi,hit]

/-- Transport each successful fetch and state transition to a second machine. -/
theorem Steps.embed {J : Type u'} {T : Type v'} {other : List J} {atPC : T → Nat}
    {next : J → T → T} (instruction : I → J) (state : S → T)
    (fetch : ∀ s c, prog[pc s]?=some c → other[atPC (state s)]?=some (instruction c))
    (commute : ∀ c s, next (instruction c) (state s)=state (step c s))
    {k : Nat} {s t : S} (trace : Steps prog pc step k s t) :
    Steps other atPC next k (state s) (state t) := by
  induction trace with
  | zero => exact .zero _
  | more hit _ ih =>
    exact .more (fetch _ _ hit) (by simpa only [commute] using ih)

end W254

namespace W254

open OMA.S_mo_515627

abbrev Exec (prog : List Instruction) (w : Nat → Nat → ℝ) (oracle : EdgeOracle) (limit : Nat) :=
  Steps prog Registers.pc (fun c s => advance c s w oracle limit)

theorem run_eq_evaluate (prog : List Instruction) (w : Nat → Nat → ℝ)
    (oracle : EdgeOracle) (limit fuel : Nat) (s : Registers) :
    run prog w oracle limit fuel s =
      evaluate prog Registers.pc (fun c s => advance c s w oracle limit) fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases fetch : prog[s.pc]? with
    | none => simp only [run,evaluate,fetch]
    | some c => simpa only [run,evaluate,fetch] using ih (advance c s w oracle limit)

variable {prog : List Instruction} {w : Nat → Nat → ℝ} {oracle : EdgeOracle} {limit : Nat}

theorem exec_run_halted {s t : Registers} {ticks fuel : Nat} (trace : Exec prog w oracle limit ticks s t)
    (budget : ticks ≤ fuel) (halt : prog[t.pc]?=none) : run prog w oracle limit fuel s=t := by
  rw [run_eq_evaluate]
  exact trace.eval_halted budget halt

theorem exec_run_at_end {s t : Registers} {ticks fuel : Nat} (trace : Exec prog w oracle limit ticks s t)
    (budget : ticks ≤ fuel) (atEnd : prog.length ≤ t.pc) : run prog w oracle limit fuel s=t :=
  exec_run_halted trace budget (List.getElem?_eq_none atEnd)

theorem FitsAt.exec_single {base i : Nat} {block : List Instruction} {c : Instruction}
    (fits : FitsAt prog base block) {s : Registers} (address : s.pc=base+i) (hit : block[i]?=some c) :
    Exec prog w oracle limit 1 s (advance c s w oracle limit) :=
  Steps.single (address ▸ fits.fetch hit)

/-- Shift absolute jump targets when inserting a locally addressed program into a larger one. -/
def relocate (base : Nat) : Instruction → Instruction
  | .branchN a b yes no => .branchN a b (base+yes) (base+no)
  | .branchR a b yes no => .branchR a b (base+yes) (base+no)
  | c => c

def shiftPC (base : Nat) (s : Registers) : Registers := {s with pc := base+s.pc}

private theorem offset_ite (p : Prop) [Decidable p] (base yes no : Nat) :
    (if p then base+yes else base+no)=base+(if p then yes else no) := by
  by_cases h : p <;> simp [h]

theorem advance_relocated (base : Nat) (c : Instruction) (s : Registers)
    (w : Nat → Nat → ℝ) (oracle : EdgeOracle) (limit : Nat) :
    advance (relocate base c) (shiftPC base s) w oracle limit =
      shiftPC base (advance c s w oracle limit) := by
  cases s with
  | mk p nr rr table =>
    cases c <;> try rfl
    case branchN a b yes no =>
      exact congrArg (fun addr => Registers.mk addr nr rr table) (offset_ite (nr a ≤ nr b) base yes no)
    case branchR a b yes no =>
      exact congrArg (fun addr => Registers.mk addr nr rr table) (offset_ite (rr a ≤ rr b) base yes no)

theorem exec_relocate {block : List Instruction} {base ticks : Nat} {s t : Registers}
    (fits : FitsAt prog base (block.map (relocate base))) (trace : Exec block w oracle limit ticks s t) :
    Exec prog w oracle limit ticks (shiftPC base s) (shiftPC base t) := by
  apply Steps.embed (relocate base) (shiftPC base) _ _ trace
  · intro s c hit
    change prog[base+s.pc]? = some (relocate base c)
    exact fits.fetch (by simp only [List.getElem?_map,hit,Option.map_some])
  · intro c s
    exact advance_relocated base c s w oracle limit


end W254

namespace OMA.TspRecovery

open OMA.S_mo_515627

/-- The uniform endpoint-oracle program; tour mode emits the removed pivot first. -/
def program (tour : Bool) : List Instruction := [
  -- Natural register 0 initially contains the input order. The active-list and output buffers have separate addresses above it.
  -- start at 0
  .nset 1 0,
  .nset 2 1,
  .nset 20 (if tour then 1 else 0),
  .nset 21 64,
  .nplus 4 0 21,
  .nplus 5 4 0,
  .nminus 3 0 2,
  .nminus 6 0 20,
  .nset 7 0,
  .nset 18 0,
  .nset 19 1,
  .rconst 0 0,
  .rconst 1 1,
  .rconst 2 3,
  .rconst 3 0,
  .rconst 5 1,
  .rconst 7 6,
  .branchN 20 1 20 18,
  -- The last original vertex is the cycle pivot. Its label is emitted first.
  -- tour_start at 18
  .nstore 5 3,
  .nset 18 1,
  -- Initialize the array of distinct original labels and copy the active size into a real register.
  -- initialize at 20
  .branchN 6 7 26 21,
  -- initialize_body at 21
  .nplus 9 4 7,
  .nstore 9 7,
  .nplus 7 7 2,
  .rplus 3 3 1,
  .branchN 1 1 20 20,
  -- Three times one plus the sum of squared weights bounds every effective weight, including the cycle-pivot correction.
  -- bound_start at 26
  .nset 7 0,
  -- bound_i at 27
  .branchN 0 7 37 28,
  -- bound_j_start at 28
  .nset 8 0,
  -- bound_j at 29
  .branchN 0 8 35 30,
  -- bound_term at 30
  .readWeight 11 7 8,
  .rtimes 11 11 11,
  .rplus 5 5 11,
  .nplus 8 8 2,
  .branchN 1 1 29 29,
  -- bound_i_next at 35
  .nplus 7 7 2,
  .branchN 1 1 27 27,
  -- bound_done at 37
  .rtimes 4 2 5,
  .rplus 4 4 1,
  -- Each iteration emits one optimal-path vertex. The surviving endpoint label stays fixed after the first query.
  -- outer at 39
  .branchN 6 2 109 40,
  -- matrix at 40
  .rtimes 6 7 3,
  .rplus 6 6 1,
  .rtimes 6 6 4,
  .nset 7 0,
  -- matrix_i at 44
  .branchN 6 7 83 45,
  -- matrix_i_body at 45
  .nplus 9 4 7,
  .nload 10 9,
  .nset 8 0,
  -- matrix_j at 48
  .branchN 6 8 81 49,
  -- matrix_j_body at 49
  .nplus 9 4 8,
  .nload 11 9,
  .readWeight 8 10 11,
  .branchN 20 1 57 53,
  -- pair_cycle at 53
  .readWeight 11 3 10,
  .rminus 8 8 11,
  .readWeight 11 3 11,
  .rminus 8 8 11,
  -- pair_end at 57
  .branchN 19 1 58 78,
  -- Use the original effective weights for each new query, with the previous label as the pivot and the fixed terminal as the pin.
  -- pin at 58
  .readWeight 9 16 10,
  .branchN 20 1 64 60,
  -- left_cycle at 60
  .readWeight 11 3 16,
  .rminus 9 9 11,
  .readWeight 11 3 10,
  .rminus 9 9 11,
  -- left_end at 64
  .readWeight 10 16 11,
  .branchN 20 1 70 66,
  -- right_cycle at 66
  .readWeight 11 3 16,
  .rminus 10 10 11,
  .readWeight 11 3 11,
  .rminus 10 10 11,
  -- right_end at 70
  .rminus 8 8 9,
  .rminus 8 8 10,
  .branchN 10 15 73 75,
  -- left_le at 73
  .branchN 15 10 74 75,
  -- left_eq at 74
  .rplus 8 8 6,
  -- right_cmp at 75
  .branchN 11 15 76 78,
  -- right_le at 76
  .branchN 15 11 77 78,
  -- right_eq at 77
  .rplus 8 8 6,
  -- entry at 78
  .queryEntry 7 8 8,
  .nplus 8 8 2,
  .branchN 1 1 48 48,
  -- matrix_i_next at 81
  .nplus 7 7 2,
  .branchN 1 1 44 44,
  -- ask at 83
  .ask 6 12 13,
  .nplus 9 4 12,
  .nload 10 9,
  .nplus 9 4 13,
  .nload 11 9,
  .branchN 19 1 92 89,
  -- first_query at 89
  .nplus 15 11 1,
  .nset 19 0,
  .branchN 1 1 97 97,
  -- which at 92
  .branchN 10 15 93 97,
  -- which_le at 93
  .branchN 15 10 94 97,
  -- select_right at 94
  .nplus 14 13 1,
  .nplus 16 11 1,
  .branchN 1 1 99 99,
  -- select_left at 97
  .nplus 14 12 1,
  .nplus 16 10 1,
  -- Append the selected label and remove it by exchanging its active-array slot with the last slot.
  -- remove at 99
  .nplus 9 5 18,
  .nstore 9 16,
  .nplus 18 18 2,
  .nminus 6 6 2,
  .rminus 3 3 1,
  .nplus 9 4 6,
  .nload 17 9,
  .nplus 9 4 14,
  .nstore 9 17,
  .branchN 1 1 39 39,
  -- final_vertex at 109
  .nload 17 4,
  .nplus 9 5 18,
  .nstore 9 17,
  .nset 21 32,
  .nplus 7 0 1,
  -- Copy positions at least 32 before overwriting the finite control registers.
  -- copy_high at 114
  .branchN 7 21 120 115,
  -- copy_one at 115
  .nminus 7 7 2,
  .nplus 9 5 7,
  .nload 17 9,
  .nstore 7 17,
  .branchN 1 1 114 114,
  -- Prepare all source addresses first. Overwriting a register with its own indirect load is then safe for all 32 final outputs.
  -- copy_low at 120
  .nplus 31 5 1,
  .nset 30 1,
  .nset 0 0,
  .nplus 0 31 0,
  .nset 1 1,
  .nplus 1 31 1,
  .nset 2 2,
  .nplus 2 31 2,
  .nset 3 3,
  .nplus 3 31 3,
  .nset 4 4,
  .nplus 4 31 4,
  .nset 5 5,
  .nplus 5 31 5,
  .nset 6 6,
  .nplus 6 31 6,
  .nset 7 7,
  .nplus 7 31 7,
  .nset 8 8,
  .nplus 8 31 8,
  .nset 9 9,
  .nplus 9 31 9,
  .nset 10 10,
  .nplus 10 31 10,
  .nset 11 11,
  .nplus 11 31 11,
  .nset 12 12,
  .nplus 12 31 12,
  .nset 13 13,
  .nplus 13 31 13,
  .nset 14 14,
  .nplus 14 31 14,
  .nset 15 15,
  .nplus 15 31 15,
  .nset 16 16,
  .nplus 16 31 16,
  .nset 17 17,
  .nplus 17 31 17,
  .nset 18 18,
  .nplus 18 31 18,
  .nset 19 19,
  .nplus 19 31 19,
  .nset 20 20,
  .nplus 20 31 20,
  .nset 21 21,
  .nplus 21 31 21,
  .nset 22 22,
  .nplus 22 31 22,
  .nset 23 23,
  .nplus 23 31 23,
  .nset 24 24,
  .nplus 24 31 24,
  .nset 25 25,
  .nplus 25 31 25,
  .nset 26 26,
  .nplus 26 31 26,
  .nset 27 27,
  .nplus 27 31 27,
  .nset 28 28,
  .nplus 28 31 28,
  .nset 29 29,
  .nplus 29 31 29,
  .nplus 31 29 30,
  .nplus 31 31 30,
  .nplus 30 29 30,
  .nload 0 0,
  .nload 1 1,
  .nload 2 2,
  .nload 3 3,
  .nload 4 4,
  .nload 5 5,
  .nload 6 6,
  .nload 7 7,
  .nload 8 8,
  .nload 9 9,
  .nload 10 10,
  .nload 11 11,
  .nload 12 12,
  .nload 13 13,
  .nload 14 14,
  .nload 15 15,
  .nload 16 16,
  .nload 17 17,
  .nload 18 18,
  .nload 19 19,
  .nload 20 20,
  .nload 21 21,
  .nload 22 22,
  .nload 23 23,
  .nload 24 24,
  .nload 25 25,
  .nload 26 26,
  .nload 27 27,
  .nload 28 28,
  .nload 29 29,
  .nload 30 30,
  .nload 31 31]

theorem program_length (tour : Bool) : (program tour).length = 217 := by
  cases tour <;> rfl

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

def codeAt (tour : Bool) (pc : Nat) : Instruction :=
  (program tour)[pc]?.getD (.nset 1 0)

def follow (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) :
    List Nat → Registers → Registers
  | [],s => s
  | pc::pcs,s => follow tour w o limit pcs (advance (codeAt tour pc) s w o limit)

def aligned (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) :
    List Nat → Registers → Prop
  | [],_ => True
  | pc::pcs,s => (s.pc=pc ∧ aligned tour w o limit pcs (advance (codeAt tour pc) s w o limit))

theorem follow_sound (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (pcs : List Nat) (s : Registers) (valid : ∀ i∈pcs, i < 217)
    (agree : aligned tour w o limit pcs s) :
    W254.Exec (program tour) w o limit pcs.length s (follow tour w o limit pcs s) := by
  induction pcs generalizing s with
  | nil => exact .zero s
  | cons pc pcs ih =>
    have hlt : pc < (program tour).length := by rw [program_length]; exact valid pc (by simp)
    have hit : (program tour)[s.pc]?=some (codeAt tour pc) := by
      rw [agree.1]
      simp only [codeAt,List.getElem?_eq_getElem hlt,Option.getD_some]
    exact .more hit (ih _ (fun i hi => valid i (.tail _ hi)) agree.2)

@[simp] theorem codeAt_0 (tour : Bool) : codeAt tour 0 = .nset 1 0 := rfl
@[simp] theorem codeAt_1 (tour : Bool) : codeAt tour 1 = .nset 2 1 := rfl
@[simp] theorem codeAt_2 (tour : Bool) : codeAt tour 2 = .nset 20 (if tour then 1 else 0) := rfl
@[simp] theorem codeAt_3 (tour : Bool) : codeAt tour 3 = .nset 21 64 := rfl
@[simp] theorem codeAt_4 (tour : Bool) : codeAt tour 4 = .nplus 4 0 21 := rfl
@[simp] theorem codeAt_5 (tour : Bool) : codeAt tour 5 = .nplus 5 4 0 := rfl
@[simp] theorem codeAt_6 (tour : Bool) : codeAt tour 6 = .nminus 3 0 2 := rfl
@[simp] theorem codeAt_7 (tour : Bool) : codeAt tour 7 = .nminus 6 0 20 := rfl
@[simp] theorem codeAt_8 (tour : Bool) : codeAt tour 8 = .nset 7 0 := rfl
@[simp] theorem codeAt_9 (tour : Bool) : codeAt tour 9 = .nset 18 0 := rfl
@[simp] theorem codeAt_10 (tour : Bool) : codeAt tour 10 = .nset 19 1 := rfl
@[simp] theorem codeAt_11 (tour : Bool) : codeAt tour 11 = .rconst 0 0 := rfl
@[simp] theorem codeAt_12 (tour : Bool) : codeAt tour 12 = .rconst 1 1 := rfl
@[simp] theorem codeAt_13 (tour : Bool) : codeAt tour 13 = .rconst 2 3 := rfl
@[simp] theorem codeAt_14 (tour : Bool) : codeAt tour 14 = .rconst 3 0 := rfl
@[simp] theorem codeAt_15 (tour : Bool) : codeAt tour 15 = .rconst 5 1 := rfl
@[simp] theorem codeAt_16 (tour : Bool) : codeAt tour 16 = .rconst 7 6 := rfl
@[simp] theorem codeAt_17 (tour : Bool) : codeAt tour 17 = .branchN 20 1 20 18 := rfl
@[simp] theorem codeAt_18 (tour : Bool) : codeAt tour 18 = .nstore 5 3 := rfl
@[simp] theorem codeAt_19 (tour : Bool) : codeAt tour 19 = .nset 18 1 := rfl
@[simp] theorem codeAt_20 (tour : Bool) : codeAt tour 20 = .branchN 6 7 26 21 := rfl
@[simp] theorem codeAt_21 (tour : Bool) : codeAt tour 21 = .nplus 9 4 7 := rfl
@[simp] theorem codeAt_22 (tour : Bool) : codeAt tour 22 = .nstore 9 7 := rfl
@[simp] theorem codeAt_23 (tour : Bool) : codeAt tour 23 = .nplus 7 7 2 := rfl
@[simp] theorem codeAt_24 (tour : Bool) : codeAt tour 24 = .rplus 3 3 1 := rfl
@[simp] theorem codeAt_25 (tour : Bool) : codeAt tour 25 = .branchN 1 1 20 20 := rfl
@[simp] theorem codeAt_26 (tour : Bool) : codeAt tour 26 = .nset 7 0 := rfl
@[simp] theorem codeAt_27 (tour : Bool) : codeAt tour 27 = .branchN 0 7 37 28 := rfl
@[simp] theorem codeAt_28 (tour : Bool) : codeAt tour 28 = .nset 8 0 := rfl
@[simp] theorem codeAt_29 (tour : Bool) : codeAt tour 29 = .branchN 0 8 35 30 := rfl
@[simp] theorem codeAt_30 (tour : Bool) : codeAt tour 30 = .readWeight 11 7 8 := rfl
@[simp] theorem codeAt_31 (tour : Bool) : codeAt tour 31 = .rtimes 11 11 11 := rfl
@[simp] theorem codeAt_32 (tour : Bool) : codeAt tour 32 = .rplus 5 5 11 := rfl
@[simp] theorem codeAt_33 (tour : Bool) : codeAt tour 33 = .nplus 8 8 2 := rfl
@[simp] theorem codeAt_34 (tour : Bool) : codeAt tour 34 = .branchN 1 1 29 29 := rfl
@[simp] theorem codeAt_35 (tour : Bool) : codeAt tour 35 = .nplus 7 7 2 := rfl
@[simp] theorem codeAt_36 (tour : Bool) : codeAt tour 36 = .branchN 1 1 27 27 := rfl
@[simp] theorem codeAt_37 (tour : Bool) : codeAt tour 37 = .rtimes 4 2 5 := rfl
@[simp] theorem codeAt_38 (tour : Bool) : codeAt tour 38 = .rplus 4 4 1 := rfl
@[simp] theorem codeAt_39 (tour : Bool) : codeAt tour 39 = .branchN 6 2 109 40 := rfl
@[simp] theorem codeAt_40 (tour : Bool) : codeAt tour 40 = .rtimes 6 7 3 := rfl
@[simp] theorem codeAt_41 (tour : Bool) : codeAt tour 41 = .rplus 6 6 1 := rfl
@[simp] theorem codeAt_42 (tour : Bool) : codeAt tour 42 = .rtimes 6 6 4 := rfl
@[simp] theorem codeAt_43 (tour : Bool) : codeAt tour 43 = .nset 7 0 := rfl
@[simp] theorem codeAt_44 (tour : Bool) : codeAt tour 44 = .branchN 6 7 83 45 := rfl
@[simp] theorem codeAt_45 (tour : Bool) : codeAt tour 45 = .nplus 9 4 7 := rfl
@[simp] theorem codeAt_46 (tour : Bool) : codeAt tour 46 = .nload 10 9 := rfl
@[simp] theorem codeAt_47 (tour : Bool) : codeAt tour 47 = .nset 8 0 := rfl
@[simp] theorem codeAt_48 (tour : Bool) : codeAt tour 48 = .branchN 6 8 81 49 := rfl
@[simp] theorem codeAt_49 (tour : Bool) : codeAt tour 49 = .nplus 9 4 8 := rfl
@[simp] theorem codeAt_50 (tour : Bool) : codeAt tour 50 = .nload 11 9 := rfl
@[simp] theorem codeAt_51 (tour : Bool) : codeAt tour 51 = .readWeight 8 10 11 := rfl
@[simp] theorem codeAt_52 (tour : Bool) : codeAt tour 52 = .branchN 20 1 57 53 := rfl
@[simp] theorem codeAt_53 (tour : Bool) : codeAt tour 53 = .readWeight 11 3 10 := rfl
@[simp] theorem codeAt_54 (tour : Bool) : codeAt tour 54 = .rminus 8 8 11 := rfl
@[simp] theorem codeAt_55 (tour : Bool) : codeAt tour 55 = .readWeight 11 3 11 := rfl
@[simp] theorem codeAt_56 (tour : Bool) : codeAt tour 56 = .rminus 8 8 11 := rfl
@[simp] theorem codeAt_57 (tour : Bool) : codeAt tour 57 = .branchN 19 1 58 78 := rfl
@[simp] theorem codeAt_58 (tour : Bool) : codeAt tour 58 = .readWeight 9 16 10 := rfl
@[simp] theorem codeAt_59 (tour : Bool) : codeAt tour 59 = .branchN 20 1 64 60 := rfl
@[simp] theorem codeAt_60 (tour : Bool) : codeAt tour 60 = .readWeight 11 3 16 := rfl
@[simp] theorem codeAt_61 (tour : Bool) : codeAt tour 61 = .rminus 9 9 11 := rfl
@[simp] theorem codeAt_62 (tour : Bool) : codeAt tour 62 = .readWeight 11 3 10 := rfl
@[simp] theorem codeAt_63 (tour : Bool) : codeAt tour 63 = .rminus 9 9 11 := rfl
@[simp] theorem codeAt_64 (tour : Bool) : codeAt tour 64 = .readWeight 10 16 11 := rfl
@[simp] theorem codeAt_65 (tour : Bool) : codeAt tour 65 = .branchN 20 1 70 66 := rfl
@[simp] theorem codeAt_66 (tour : Bool) : codeAt tour 66 = .readWeight 11 3 16 := rfl
@[simp] theorem codeAt_67 (tour : Bool) : codeAt tour 67 = .rminus 10 10 11 := rfl
@[simp] theorem codeAt_68 (tour : Bool) : codeAt tour 68 = .readWeight 11 3 11 := rfl
@[simp] theorem codeAt_69 (tour : Bool) : codeAt tour 69 = .rminus 10 10 11 := rfl
@[simp] theorem codeAt_70 (tour : Bool) : codeAt tour 70 = .rminus 8 8 9 := rfl
@[simp] theorem codeAt_71 (tour : Bool) : codeAt tour 71 = .rminus 8 8 10 := rfl
@[simp] theorem codeAt_72 (tour : Bool) : codeAt tour 72 = .branchN 10 15 73 75 := rfl
@[simp] theorem codeAt_73 (tour : Bool) : codeAt tour 73 = .branchN 15 10 74 75 := rfl
@[simp] theorem codeAt_74 (tour : Bool) : codeAt tour 74 = .rplus 8 8 6 := rfl
@[simp] theorem codeAt_75 (tour : Bool) : codeAt tour 75 = .branchN 11 15 76 78 := rfl
@[simp] theorem codeAt_76 (tour : Bool) : codeAt tour 76 = .branchN 15 11 77 78 := rfl
@[simp] theorem codeAt_77 (tour : Bool) : codeAt tour 77 = .rplus 8 8 6 := rfl
@[simp] theorem codeAt_78 (tour : Bool) : codeAt tour 78 = .queryEntry 7 8 8 := rfl
@[simp] theorem codeAt_79 (tour : Bool) : codeAt tour 79 = .nplus 8 8 2 := rfl
@[simp] theorem codeAt_80 (tour : Bool) : codeAt tour 80 = .branchN 1 1 48 48 := rfl
@[simp] theorem codeAt_81 (tour : Bool) : codeAt tour 81 = .nplus 7 7 2 := rfl
@[simp] theorem codeAt_82 (tour : Bool) : codeAt tour 82 = .branchN 1 1 44 44 := rfl
@[simp] theorem codeAt_83 (tour : Bool) : codeAt tour 83 = .ask 6 12 13 := rfl
@[simp] theorem codeAt_84 (tour : Bool) : codeAt tour 84 = .nplus 9 4 12 := rfl
@[simp] theorem codeAt_85 (tour : Bool) : codeAt tour 85 = .nload 10 9 := rfl
@[simp] theorem codeAt_86 (tour : Bool) : codeAt tour 86 = .nplus 9 4 13 := rfl
@[simp] theorem codeAt_87 (tour : Bool) : codeAt tour 87 = .nload 11 9 := rfl
@[simp] theorem codeAt_88 (tour : Bool) : codeAt tour 88 = .branchN 19 1 92 89 := rfl
@[simp] theorem codeAt_89 (tour : Bool) : codeAt tour 89 = .nplus 15 11 1 := rfl
@[simp] theorem codeAt_90 (tour : Bool) : codeAt tour 90 = .nset 19 0 := rfl
@[simp] theorem codeAt_91 (tour : Bool) : codeAt tour 91 = .branchN 1 1 97 97 := rfl
@[simp] theorem codeAt_92 (tour : Bool) : codeAt tour 92 = .branchN 10 15 93 97 := rfl
@[simp] theorem codeAt_93 (tour : Bool) : codeAt tour 93 = .branchN 15 10 94 97 := rfl
@[simp] theorem codeAt_94 (tour : Bool) : codeAt tour 94 = .nplus 14 13 1 := rfl
@[simp] theorem codeAt_95 (tour : Bool) : codeAt tour 95 = .nplus 16 11 1 := rfl
@[simp] theorem codeAt_96 (tour : Bool) : codeAt tour 96 = .branchN 1 1 99 99 := rfl
@[simp] theorem codeAt_97 (tour : Bool) : codeAt tour 97 = .nplus 14 12 1 := rfl
@[simp] theorem codeAt_98 (tour : Bool) : codeAt tour 98 = .nplus 16 10 1 := rfl
@[simp] theorem codeAt_99 (tour : Bool) : codeAt tour 99 = .nplus 9 5 18 := rfl
@[simp] theorem codeAt_100 (tour : Bool) : codeAt tour 100 = .nstore 9 16 := rfl
@[simp] theorem codeAt_101 (tour : Bool) : codeAt tour 101 = .nplus 18 18 2 := rfl
@[simp] theorem codeAt_102 (tour : Bool) : codeAt tour 102 = .nminus 6 6 2 := rfl
@[simp] theorem codeAt_103 (tour : Bool) : codeAt tour 103 = .rminus 3 3 1 := rfl
@[simp] theorem codeAt_104 (tour : Bool) : codeAt tour 104 = .nplus 9 4 6 := rfl
@[simp] theorem codeAt_105 (tour : Bool) : codeAt tour 105 = .nload 17 9 := rfl
@[simp] theorem codeAt_106 (tour : Bool) : codeAt tour 106 = .nplus 9 4 14 := rfl
@[simp] theorem codeAt_107 (tour : Bool) : codeAt tour 107 = .nstore 9 17 := rfl
@[simp] theorem codeAt_108 (tour : Bool) : codeAt tour 108 = .branchN 1 1 39 39 := rfl
@[simp] theorem codeAt_109 (tour : Bool) : codeAt tour 109 = .nload 17 4 := rfl
@[simp] theorem codeAt_110 (tour : Bool) : codeAt tour 110 = .nplus 9 5 18 := rfl
@[simp] theorem codeAt_111 (tour : Bool) : codeAt tour 111 = .nstore 9 17 := rfl
@[simp] theorem codeAt_112 (tour : Bool) : codeAt tour 112 = .nset 21 32 := rfl
@[simp] theorem codeAt_113 (tour : Bool) : codeAt tour 113 = .nplus 7 0 1 := rfl
@[simp] theorem codeAt_114 (tour : Bool) : codeAt tour 114 = .branchN 7 21 120 115 := rfl
@[simp] theorem codeAt_115 (tour : Bool) : codeAt tour 115 = .nminus 7 7 2 := rfl
@[simp] theorem codeAt_116 (tour : Bool) : codeAt tour 116 = .nplus 9 5 7 := rfl
@[simp] theorem codeAt_117 (tour : Bool) : codeAt tour 117 = .nload 17 9 := rfl
@[simp] theorem codeAt_118 (tour : Bool) : codeAt tour 118 = .nstore 7 17 := rfl
@[simp] theorem codeAt_119 (tour : Bool) : codeAt tour 119 = .branchN 1 1 114 114 := rfl
@[simp] theorem codeAt_120 (tour : Bool) : codeAt tour 120 = .nplus 31 5 1 := rfl
@[simp] theorem codeAt_121 (tour : Bool) : codeAt tour 121 = .nset 30 1 := rfl
@[simp] theorem codeAt_122 (tour : Bool) : codeAt tour 122 = .nset 0 0 := rfl
@[simp] theorem codeAt_123 (tour : Bool) : codeAt tour 123 = .nplus 0 31 0 := rfl
@[simp] theorem codeAt_124 (tour : Bool) : codeAt tour 124 = .nset 1 1 := rfl
@[simp] theorem codeAt_125 (tour : Bool) : codeAt tour 125 = .nplus 1 31 1 := rfl
@[simp] theorem codeAt_126 (tour : Bool) : codeAt tour 126 = .nset 2 2 := rfl
@[simp] theorem codeAt_127 (tour : Bool) : codeAt tour 127 = .nplus 2 31 2 := rfl
@[simp] theorem codeAt_128 (tour : Bool) : codeAt tour 128 = .nset 3 3 := rfl
@[simp] theorem codeAt_129 (tour : Bool) : codeAt tour 129 = .nplus 3 31 3 := rfl
@[simp] theorem codeAt_130 (tour : Bool) : codeAt tour 130 = .nset 4 4 := rfl
@[simp] theorem codeAt_131 (tour : Bool) : codeAt tour 131 = .nplus 4 31 4 := rfl
@[simp] theorem codeAt_132 (tour : Bool) : codeAt tour 132 = .nset 5 5 := rfl
@[simp] theorem codeAt_133 (tour : Bool) : codeAt tour 133 = .nplus 5 31 5 := rfl
@[simp] theorem codeAt_134 (tour : Bool) : codeAt tour 134 = .nset 6 6 := rfl
@[simp] theorem codeAt_135 (tour : Bool) : codeAt tour 135 = .nplus 6 31 6 := rfl
@[simp] theorem codeAt_136 (tour : Bool) : codeAt tour 136 = .nset 7 7 := rfl
@[simp] theorem codeAt_137 (tour : Bool) : codeAt tour 137 = .nplus 7 31 7 := rfl
@[simp] theorem codeAt_138 (tour : Bool) : codeAt tour 138 = .nset 8 8 := rfl
@[simp] theorem codeAt_139 (tour : Bool) : codeAt tour 139 = .nplus 8 31 8 := rfl
@[simp] theorem codeAt_140 (tour : Bool) : codeAt tour 140 = .nset 9 9 := rfl
@[simp] theorem codeAt_141 (tour : Bool) : codeAt tour 141 = .nplus 9 31 9 := rfl
@[simp] theorem codeAt_142 (tour : Bool) : codeAt tour 142 = .nset 10 10 := rfl
@[simp] theorem codeAt_143 (tour : Bool) : codeAt tour 143 = .nplus 10 31 10 := rfl
@[simp] theorem codeAt_144 (tour : Bool) : codeAt tour 144 = .nset 11 11 := rfl
@[simp] theorem codeAt_145 (tour : Bool) : codeAt tour 145 = .nplus 11 31 11 := rfl
@[simp] theorem codeAt_146 (tour : Bool) : codeAt tour 146 = .nset 12 12 := rfl
@[simp] theorem codeAt_147 (tour : Bool) : codeAt tour 147 = .nplus 12 31 12 := rfl
@[simp] theorem codeAt_148 (tour : Bool) : codeAt tour 148 = .nset 13 13 := rfl
@[simp] theorem codeAt_149 (tour : Bool) : codeAt tour 149 = .nplus 13 31 13 := rfl
@[simp] theorem codeAt_150 (tour : Bool) : codeAt tour 150 = .nset 14 14 := rfl
@[simp] theorem codeAt_151 (tour : Bool) : codeAt tour 151 = .nplus 14 31 14 := rfl
@[simp] theorem codeAt_152 (tour : Bool) : codeAt tour 152 = .nset 15 15 := rfl
@[simp] theorem codeAt_153 (tour : Bool) : codeAt tour 153 = .nplus 15 31 15 := rfl
@[simp] theorem codeAt_154 (tour : Bool) : codeAt tour 154 = .nset 16 16 := rfl
@[simp] theorem codeAt_155 (tour : Bool) : codeAt tour 155 = .nplus 16 31 16 := rfl
@[simp] theorem codeAt_156 (tour : Bool) : codeAt tour 156 = .nset 17 17 := rfl
@[simp] theorem codeAt_157 (tour : Bool) : codeAt tour 157 = .nplus 17 31 17 := rfl
@[simp] theorem codeAt_158 (tour : Bool) : codeAt tour 158 = .nset 18 18 := rfl
@[simp] theorem codeAt_159 (tour : Bool) : codeAt tour 159 = .nplus 18 31 18 := rfl
@[simp] theorem codeAt_160 (tour : Bool) : codeAt tour 160 = .nset 19 19 := rfl
@[simp] theorem codeAt_161 (tour : Bool) : codeAt tour 161 = .nplus 19 31 19 := rfl
@[simp] theorem codeAt_162 (tour : Bool) : codeAt tour 162 = .nset 20 20 := rfl
@[simp] theorem codeAt_163 (tour : Bool) : codeAt tour 163 = .nplus 20 31 20 := rfl
@[simp] theorem codeAt_164 (tour : Bool) : codeAt tour 164 = .nset 21 21 := rfl
@[simp] theorem codeAt_165 (tour : Bool) : codeAt tour 165 = .nplus 21 31 21 := rfl
@[simp] theorem codeAt_166 (tour : Bool) : codeAt tour 166 = .nset 22 22 := rfl
@[simp] theorem codeAt_167 (tour : Bool) : codeAt tour 167 = .nplus 22 31 22 := rfl
@[simp] theorem codeAt_168 (tour : Bool) : codeAt tour 168 = .nset 23 23 := rfl
@[simp] theorem codeAt_169 (tour : Bool) : codeAt tour 169 = .nplus 23 31 23 := rfl
@[simp] theorem codeAt_170 (tour : Bool) : codeAt tour 170 = .nset 24 24 := rfl
@[simp] theorem codeAt_171 (tour : Bool) : codeAt tour 171 = .nplus 24 31 24 := rfl
@[simp] theorem codeAt_172 (tour : Bool) : codeAt tour 172 = .nset 25 25 := rfl
@[simp] theorem codeAt_173 (tour : Bool) : codeAt tour 173 = .nplus 25 31 25 := rfl
@[simp] theorem codeAt_174 (tour : Bool) : codeAt tour 174 = .nset 26 26 := rfl
@[simp] theorem codeAt_175 (tour : Bool) : codeAt tour 175 = .nplus 26 31 26 := rfl
@[simp] theorem codeAt_176 (tour : Bool) : codeAt tour 176 = .nset 27 27 := rfl
@[simp] theorem codeAt_177 (tour : Bool) : codeAt tour 177 = .nplus 27 31 27 := rfl
@[simp] theorem codeAt_178 (tour : Bool) : codeAt tour 178 = .nset 28 28 := rfl
@[simp] theorem codeAt_179 (tour : Bool) : codeAt tour 179 = .nplus 28 31 28 := rfl
@[simp] theorem codeAt_180 (tour : Bool) : codeAt tour 180 = .nset 29 29 := rfl
@[simp] theorem codeAt_181 (tour : Bool) : codeAt tour 181 = .nplus 29 31 29 := rfl
@[simp] theorem codeAt_182 (tour : Bool) : codeAt tour 182 = .nplus 31 29 30 := rfl
@[simp] theorem codeAt_183 (tour : Bool) : codeAt tour 183 = .nplus 31 31 30 := rfl
@[simp] theorem codeAt_184 (tour : Bool) : codeAt tour 184 = .nplus 30 29 30 := rfl
@[simp] theorem codeAt_185 (tour : Bool) : codeAt tour 185 = .nload 0 0 := rfl
@[simp] theorem codeAt_186 (tour : Bool) : codeAt tour 186 = .nload 1 1 := rfl
@[simp] theorem codeAt_187 (tour : Bool) : codeAt tour 187 = .nload 2 2 := rfl
@[simp] theorem codeAt_188 (tour : Bool) : codeAt tour 188 = .nload 3 3 := rfl
@[simp] theorem codeAt_189 (tour : Bool) : codeAt tour 189 = .nload 4 4 := rfl
@[simp] theorem codeAt_190 (tour : Bool) : codeAt tour 190 = .nload 5 5 := rfl
@[simp] theorem codeAt_191 (tour : Bool) : codeAt tour 191 = .nload 6 6 := rfl
@[simp] theorem codeAt_192 (tour : Bool) : codeAt tour 192 = .nload 7 7 := rfl
@[simp] theorem codeAt_193 (tour : Bool) : codeAt tour 193 = .nload 8 8 := rfl
@[simp] theorem codeAt_194 (tour : Bool) : codeAt tour 194 = .nload 9 9 := rfl
@[simp] theorem codeAt_195 (tour : Bool) : codeAt tour 195 = .nload 10 10 := rfl
@[simp] theorem codeAt_196 (tour : Bool) : codeAt tour 196 = .nload 11 11 := rfl
@[simp] theorem codeAt_197 (tour : Bool) : codeAt tour 197 = .nload 12 12 := rfl
@[simp] theorem codeAt_198 (tour : Bool) : codeAt tour 198 = .nload 13 13 := rfl
@[simp] theorem codeAt_199 (tour : Bool) : codeAt tour 199 = .nload 14 14 := rfl
@[simp] theorem codeAt_200 (tour : Bool) : codeAt tour 200 = .nload 15 15 := rfl
@[simp] theorem codeAt_201 (tour : Bool) : codeAt tour 201 = .nload 16 16 := rfl
@[simp] theorem codeAt_202 (tour : Bool) : codeAt tour 202 = .nload 17 17 := rfl
@[simp] theorem codeAt_203 (tour : Bool) : codeAt tour 203 = .nload 18 18 := rfl
@[simp] theorem codeAt_204 (tour : Bool) : codeAt tour 204 = .nload 19 19 := rfl
@[simp] theorem codeAt_205 (tour : Bool) : codeAt tour 205 = .nload 20 20 := rfl
@[simp] theorem codeAt_206 (tour : Bool) : codeAt tour 206 = .nload 21 21 := rfl
@[simp] theorem codeAt_207 (tour : Bool) : codeAt tour 207 = .nload 22 22 := rfl
@[simp] theorem codeAt_208 (tour : Bool) : codeAt tour 208 = .nload 23 23 := rfl
@[simp] theorem codeAt_209 (tour : Bool) : codeAt tour 209 = .nload 24 24 := rfl
@[simp] theorem codeAt_210 (tour : Bool) : codeAt tour 210 = .nload 25 25 := rfl
@[simp] theorem codeAt_211 (tour : Bool) : codeAt tour 211 = .nload 26 26 := rfl
@[simp] theorem codeAt_212 (tour : Bool) : codeAt tour 212 = .nload 27 27 := rfl
@[simp] theorem codeAt_213 (tour : Bool) : codeAt tour 213 = .nload 28 28 := rfl
@[simp] theorem codeAt_214 (tour : Bool) : codeAt tour 214 = .nload 29 29 := rfl
@[simp] theorem codeAt_215 (tour : Bool) : codeAt tour 215 = .nload 30 30 := rfl
@[simp] theorem codeAt_216 (tour : Bool) : codeAt tour 216 = .nload 31 31 := rfl

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

def initialRegisters (n : Nat) : Registers :=
  ⟨0,Function.update (fun _ => 0) 0 n,fun _ => 0,fun _ => 0⟩

/-- The loop at PC 20 starts with disjoint active and output arrays and a fixed pivot. -/
structure AtInitialize (tour : Bool) (n : Nat) (s : Registers) : Prop where
  address : s.pc=20
  size : s.natReg 0=n
  zero : s.natReg 1=0
  one : s.natReg 2=1
  pivot : s.natReg 3=n-1
  base : s.natReg 4=n+64
  output : s.natReg 5=n+64+n
  active : s.natReg 6=n-(if tour then 1 else 0)
  index : s.natReg 7=0
  emitted : s.natReg 18=(if tour then 1 else 0)
  firstQuery : s.natReg 19=1
  mode : s.natReg 20=(if tour then 1 else 0)
  count : s.realReg 3=0
  unit : s.realReg 1=1
  multiplier : s.realReg 2=3
  boundSeed : s.realReg 5=1
  pinScale : s.realReg 7=6
  query : s.query=fun _ => 0
  pivotOutput : tour=true → s.natReg (n+64+n)=n-1

theorem header_exec (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) :
    ∃ ticks t, W254.Exec (program tour) w o limit ticks (initialRegisters n) t ∧
      ticks=(if tour then 20 else 18) ∧ AtInitialize tour n t := by
  cases tour with
  | false =>
    let pcs : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
    let t := follow false w o limit pcs (initialRegisters n)
    refine ⟨18,t,?_,rfl,?_⟩
    · exact follow_sound false w o limit pcs _ (by decide) (by
        simp [pcs,aligned,advance,initialRegisters,Function.update])
    · constructor <;> simp [t,pcs,follow,advance,initialRegisters,Function.update]
  | true =>
    let pcs : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
    let t := follow true w o limit pcs (initialRegisters n)
    refine ⟨20,t,?_,rfl,?_⟩
    · exact follow_sound true w o limit pcs _ (by decide) (by
        simp (disch := omega) [pcs,aligned,advance,initialRegisters,Function.update])
    · constructor <;> simp (disch := omega) [t,pcs,follow,advance,initialRegisters,Function.update] <;> omega

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- The first i live slots hold their original labels. All later output cells retain their input value. -/
structure InitPrefix (start : Registers) (base m i : Nat) (s : Registers) : Prop where
  pc : s.pc=20
  counter : s.natReg 7=i
  realCount : s.realReg 3=(i : ℝ)
  controls : ∀ a, a < base → a≠7 → a≠9 → s.natReg a=start.natReg a
  labels : ∀ k, k < i → s.natReg (base+k)=k
  output : ∀ a, base+m ≤ a → s.natReg a=start.natReg a
  realControls : ∀ a, a≠3 → s.realReg a=start.realReg a
  query : s.query=start.query

private theorem init_one (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    {start s : Registers} {base m i : Nat} (large : 32 ≤ base)
    (baseReg : start.natReg 4=base) (sizeReg : start.natReg 6=m)
    (oneReg : start.natReg 2=1) (realUnit : start.realReg 1=1)
    (old : InitPrefix start base m i s) (more : i < m) :
    ∃ t, W254.Exec (program tour) w o limit 6 s t ∧ InitPrefix start base m (i+1) t := by
  have hb : s.natReg 4=base := (old.controls 4 (by omega) (by decide) (by decide)).trans baseReg
  have hm : s.natReg 6=m := (old.controls 6 (by omega) (by decide) (by decide)).trans sizeReg
  have hu : s.natReg 2=1 := (old.controls 2 (by omega) (by decide) (by decide)).trans oneReg
  have hr : s.realReg 1=1 := (old.realControls 1 (by decide)).trans realUnit
  let pcs : List Nat := [20,21,22,23,24,25]
  let t := follow tour w o limit pcs s
  refine ⟨t,follow_sound tour w o limit pcs s (by decide) (by
    simp (disch := omega) [pcs,aligned,advance,Function.update,old.pc,hb,hm,hu,old.counter] <;> omega),?_⟩
  constructor
  · simp (disch := omega) [t,pcs,follow,advance]
  · simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb,hu] <;> omega
  · simp (disch := omega) [t,pcs,follow,advance,Function.update,old.realCount,hr]
  · intro a ha h7 h9
    have h := old.controls a ha h7 h9
    simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb,h7,h9,h] <;> omega
  · intro k hk
    by_cases eq : k=i
    · subst k
      simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb] <;> omega
    · have prior := old.labels k (by omega)
      have n7 : base+k ≠ 7 := by omega
      have n9 : base+k ≠ 9 := by omega
      simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb,prior,n7,n9,eq]
  · intro a high
    have prior := old.output a high
    have n7 : a ≠ 7 := by omega
    have n9 : a ≠ 9 := by omega
    have fresh : a ≠ base+i := by omega
    simp (disch := omega) [t,pcs,follow,advance,Function.update,old.counter,hb,prior,n7,n9,fresh]
  · intro a h
    simp [t,pcs,follow,advance,Function.update,h,old.realControls a h]
  · exact old.query

theorem initialize_array (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (start : Registers) (base m : Nat) (large : 32 ≤ base) (pc : start.pc=20)
    (baseReg : start.natReg 4=base) (sizeReg : start.natReg 6=m) (oneReg : start.natReg 2=1)
    (realUnit : start.realReg 1=1) (counter : start.natReg 7=0) (zero : start.realReg 3=0) :
    ∃ t, W254.Exec (program tour) w o limit (6*m+1) start {t with pc:=26} ∧
      InitPrefix start base m m t := by
  have rounds : ∀ i, i ≤ m → ∃ t, W254.Exec (program tour) w o limit (6*i) start t ∧
      InitPrefix start base m i t := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨start,.zero _,⟨pc,counter,by simpa using zero,fun _ _ _ _ => rfl,
        fun _ h => by omega,fun _ _ => rfl,fun _ _ => rfl,rfl⟩⟩
    | succ i ih =>
      intro le
      obtain ⟨s,first,old⟩ := ih (by omega)
      obtain ⟨t,next,new⟩ := init_one tour w o limit large baseReg sizeReg oneReg realUnit old (by omega)
      exact ⟨t,by simpa only [Nat.mul_succ] using first.trans next,new⟩
  obtain ⟨t,first,full⟩ := rounds m (Nat.le_refl _)
  have hm : t.natReg 6=m := (full.controls 6 (by omega) (by decide) (by decide)).trans sizeReg
  have hit : (program tour)[t.pc]?=some (.branchN 6 7 26 21) := by rw [full.pc]; rfl
  have step := W254.Steps.single (prog:=program tour) (pc:=Registers.pc) (s:=t)
    (step:=fun c s => advance c s w o limit) hit
  have move : advance (.branchN 6 7 26 21) t w o limit={t with pc:=26} := by
    simp [advance,hm,full.counter]
  rw [move] at step
  exact ⟨t,first.trans step,full⟩

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

noncomputable section

def inputWeight (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  if i < n ∧ j < n then w i j else 0

def effectiveWeight (n : Nat) (w : Nat → Nat → ℝ) : Nat → Nat → ℝ :=
  undirected (inputWeight n w)

def squareRow (n : Nat) (w : Nat → Nat → ℝ) (i cols : Nat) : ℝ :=
  ∑ j ∈ Finset.range cols, effectiveWeight n w i j * effectiveWeight n w i j

def squareRows (n : Nat) (w : Nat → Nat → ℝ) (rows : Nat) : ℝ :=
  ∑ i ∈ Finset.range rows, squareRow n w i n

def inputMagnitude (n : Nat) (w : Nat → Nat → ℝ) : ℝ := 1 + squareRows n w n

theorem squareRow_zero (n : Nat) (w : Nat → Nat → ℝ) (i : Nat) :
    squareRow n w i 0 = 0 := by simp [squareRow]

theorem squareRow_succ (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) :
    squareRow n w i (j+1) = squareRow n w i j + effectiveWeight n w i j * effectiveWeight n w i j :=
  Finset.sum_range_succ _ _

theorem squareRows_zero (n : Nat) (w : Nat → Nat → ℝ) : squareRows n w 0 = 0 := by
  simp [squareRows]

theorem squareRows_succ (n : Nat) (w : Nat → Nat → ℝ) (i : Nat) :
    squareRows n w (i+1) = squareRows n w i + squareRow n w i n :=
  Finset.sum_range_succ _ _

theorem effectiveWeight_symm (n : Nat) (w : Nat → Nat → ℝ) (x y : Nat) :
    effectiveWeight n w x y = effectiveWeight n w y x := by
  simp only [effectiveWeight,undirected,Nat.min_comm x y,Nat.max_comm x y]

theorem inputMagnitude_one_le (n : Nat) (w : Nat → Nat → ℝ) :
    1 ≤ inputMagnitude n w := by
  have h : 0 ≤ squareRows n w n := Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => mul_self_nonneg (effectiveWeight n w i j)))
  exact le_add_of_nonneg_right h

theorem inputMagnitude_nonneg (n : Nat) (w : Nat → Nat → ℝ) :
    0 ≤ inputMagnitude n w := le_trans zero_le_one (inputMagnitude_one_le n w)

theorem effectiveWeight_abs_le (n : Nat) (w : Nat → Nat → ℝ) (x y : Nat) :
    |effectiveWeight n w x y| ≤ inputMagnitude n w := by
  by_cases bounds : x < n ∧ y < n
  · have first : effectiveWeight n w x y * effectiveWeight n w x y ≤ squareRow n w x n :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (effectiveWeight n w x j)) (Finset.mem_range.mpr bounds.2)
    have second : squareRow n w x n ≤ squareRows n w n := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (effectiveWeight n w i j)))
      (Finset.mem_range.mpr bounds.1)
    have sqle := first.trans second
    change |effectiveWeight n w x y| ≤ 1 + squareRows n w n
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (effectiveWeight n w x y - 1/2),sq_nonneg (effectiveWeight n w x y + 1/2)]
  · have bad : ¬(min x y < n ∧ max x y < n) := fun h => bounds
      ⟨Nat.lt_of_le_of_lt (Nat.le_max_left x y) h.2,Nat.lt_of_le_of_lt (Nat.le_max_right x y) h.2⟩
    have zero : effectiveWeight n w x y = 0 := by simp [effectiveWeight,undirected,inputWeight,bad]
    rw [zero,abs_zero]
    exact le_trans zero_le_one (inputMagnitude_one_le n w)

theorem shiftedWeight_symm (n : Nat) (w : Nat → Nat → ℝ) (p x y : Nat) :
    shifted (effectiveWeight n w) (fun v => -effectiveWeight n w p v) x y =
      shifted (effectiveWeight n w) (fun v => -effectiveWeight n w p v) y x := by
  unfold shifted
  rw [effectiveWeight_symm n w x y]
  exact add_right_comm _ _ _

theorem shiftedWeight_abs_le (n : Nat) (w : Nat → Nat → ℝ) (p x y : Nat) :
    |shifted (effectiveWeight n w) (fun v => -effectiveWeight n w p v) x y| ≤
      3*inputMagnitude n w := by
  let E := effectiveWeight n w
  let D := inputMagnitude n w
  have h₁ : |E x y| ≤ D := effectiveWeight_abs_le n w x y
  have h₂ : |E p x| ≤ D := effectiveWeight_abs_le n w p x
  have h₃ : |E p y| ≤ D := effectiveWeight_abs_le n w p y
  change |(E x y + -E p x) + -E p y| ≤ 3*D
  have hxy := abs_add_le (E x y) (-E p x)
  have hz := abs_add_le (E x y + -E p x) (-E p y)
  simp only [abs_neg] at hxy hz
  linarith

theorem shiftedMagnitude_nonneg (n : Nat) (w : Nat → Nat → ℝ) :
    0 ≤ 3*inputMagnitude n w :=
  mul_nonneg (by norm_num) (inputMagnitude_nonneg n w)

end
end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- The bound scan writes only two natural counters and three real registers.
This single frame covers every input label, output label, and saved control. -/
structure BoundFrame (start s : Registers) : Prop where
  natReg : ∀ a, a ≠ 7 → a ≠ 8 → s.natReg a = start.natReg a
  realReg : ∀ a, a ≠ 4 → a ≠ 5 → a ≠ 11 → s.realReg a = start.realReg a
  query : s.query = start.query

private structure RowStart (start : Registers) (n : Nat) (w : Nat → Nat → ℝ)
    (i : Nat) (s : Registers) : Prop extends BoundFrame start s where
  pc : s.pc = 27
  row : s.natReg 7 = i
  total : s.realReg 5 = 1 + squareRows n w i

private structure CellStart (start : Registers) (n : Nat) (w : Nat → Nat → ℝ)
    (i j : Nat) (s : Registers) : Prop extends BoundFrame start s where
  pc : s.pc = 29
  row : s.natReg 7 = i
  col : s.natReg 8 = j
  total : s.realReg 5 = (1 + squareRows n w i) + squareRow n w i j

private theorem bound_cell (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (limit : Nat) {start s : Registers} {i j : Nat}
    (size : start.natReg 0=n) (unit : start.natReg 2=1)
    (more : j < n) (h : CellStart start n w i j s) :
    ∃ t, W254.Exec (program tour) (inputWeight n w) o limit 6 s t ∧
      CellStart start n w i (j+1) t := by
  let pcs : List Nat := [29,30,31,32,33,34]
  let t := follow tour (inputWeight n w) o limit pcs s
  have hn := (h.natReg 0 (by decide) (by decide)).trans size
  have hu := (h.natReg 2 (by decide) (by decide)).trans unit
  have branch : ¬s.natReg 0 ≤ s.natReg 8 := by rw [hn,h.col]; omega
  refine ⟨t,follow_sound tour _ o limit pcs s (by decide) (by
    simp [pcs,aligned,advance,Function.update,h.pc,branch]),?_⟩
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro a ha hb
    simpa [t,pcs,follow,advance,Function.update,ha,hb] using h.natReg a ha hb
  · intro a ha hb hc
    simpa [t,pcs,follow,advance,Function.update,ha,hb,hc] using h.realReg a ha hb hc
  · exact h.query
  · simp [t,pcs,follow,advance]
  · simpa [t,pcs,follow,advance,Function.update] using h.row
  · simp [t,pcs,follow,advance,Function.update,h.col,hu]
  · simp [t,pcs,follow,advance,Function.update,h.row,h.col,h.total,
      squareRow_succ,effectiveWeight,add_assoc]

private theorem bound_row (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ)
    (o : EdgeOracle) (limit : Nat) {start s : Registers} {i : Nat}
    (size : start.natReg 0=n) (unit : start.natReg 2=1)
    (more : i < n) (h : RowStart start n w i s) :
    ∃ t, W254.Exec (program tour) (inputWeight n w) o limit (5+6*n) s t ∧
      RowStart start n w (i+1) t := by
  let pcs : List Nat := [27,28]
  let beginRow := follow tour (inputWeight n w) o limit pcs s
  have hn := (h.natReg 0 (by decide) (by decide)).trans size
  have branch : ¬s.natReg 0 ≤ s.natReg 7 := by rw [hn,h.row]; omega
  have beginStep : W254.Exec (program tour) (inputWeight n w) o limit 2 s beginRow :=
    follow_sound tour _ o limit pcs s (by decide) (by simp [pcs,aligned,advance,h.pc,branch])
  have beginState : CellStart start n w i 0 beginRow := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
    · intro a ha hb
      simpa [beginRow,pcs,follow,advance,Function.update,hb] using h.natReg a ha hb
    · exact h.realReg
    · exact h.query
    · simp [beginRow,pcs,follow,advance,branch]
    · simpa [beginRow,pcs,follow,advance,Function.update] using h.row
    · simp [beginRow,pcs,follow,advance,Function.update]
    · simpa [beginRow,pcs,follow,advance,squareRow_zero] using h.total
  have columns : ∀ j, j ≤ n → ∃ t,
      W254.Exec (program tour) (inputWeight n w) o limit (6*j) beginRow t ∧
      CellStart start n w i j t := by
    intro j
    induction j with
    | zero => intro _; exact ⟨beginRow,.zero _,beginState⟩
    | succ j ih =>
      intro le
      obtain ⟨v,old,hs⟩ := ih (by omega)
      obtain ⟨v',step,new⟩ := bound_cell tour n w o limit size unit (by omega) hs
      exact ⟨v',by simpa only [Nat.mul_succ] using old.trans step,new⟩
  obtain ⟨v,cs,hv⟩ := columns n (Nat.le_refl n)
  let finishPCs : List Nat := [29,35,36]
  let t := follow tour (inputWeight n w) o limit finishPCs v
  have hsize := (hv.natReg 0 (by decide) (by decide)).trans size
  have hu := (hv.natReg 2 (by decide) (by decide)).trans unit
  have lastBranch : v.natReg 0 ≤ v.natReg 8 := by simpa only [hsize,hv.col] using Nat.le_refl n
  have finishStep : W254.Exec (program tour) (inputWeight n w) o limit 3 v t :=
    follow_sound tour _ o limit finishPCs v (by decide) (by
      simp [finishPCs,aligned,advance,hv.pc,lastBranch])
  refine ⟨t,?_,?_⟩
  · have eq : 2+6*n+3=5+6*n := by omega
    exact eq ▸ (beginStep.trans cs).trans finishStep
  · refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro a ha hb
      simpa [t,finishPCs,follow,advance,Function.update,ha] using hv.natReg a ha hb
    · exact hv.realReg
    · exact hv.query
    · simp [t,finishPCs,follow,advance]
    · simp [t,finishPCs,follow,advance,Function.update,hv.row,hu]
    · simpa [t,finishPCs,follow,advance,squareRows_succ,add_assoc] using hv.total

/-- Execute PCs 26–38 on arbitrary input and either program mode. Real register
5 stores D, real register 4 stores 3D+1, which the endpoint-penalty block uses. -/
theorem bound_scan (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) (start : Registers) (pc : start.pc=26)
    (size : start.natReg 0=n) (unit : start.natReg 2=1)
    (seed : start.realReg 5=1) (three : start.realReg 2=3) (one : start.realReg 1=1) :
    ∃ t, W254.Exec (program tour) (inputWeight n w) o limit (n*(5+6*n)+4) start t ∧
      BoundFrame start t ∧ t.pc=39 ∧ t.realReg 5=inputMagnitude n w ∧
      t.realReg 4=3*inputMagnitude n w+1 := by
  let pcs : List Nat := [26]
  let beginScan := follow tour (inputWeight n w) o limit pcs start
  have beginStep : W254.Exec (program tour) (inputWeight n w) o limit 1 start beginScan :=
    follow_sound tour _ o limit pcs start (by decide) (by simp [pcs,aligned,pc])
  have beginState : RowStart start n w 0 beginScan := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro a ha _
      simp [beginScan,pcs,follow,advance,Function.update,ha]
    · intro; intros; rfl
    · rfl
    · simp [beginScan,pcs,follow,advance,pc]
    · simp [beginScan,pcs,follow,advance,Function.update]
    · simp [beginScan,pcs,follow,advance,squareRows_zero,seed]
  have rows : ∀ i, i ≤ n → ∃ t,
      W254.Exec (program tour) (inputWeight n w) o limit (i*(5+6*n)) beginScan t ∧
      RowStart start n w i t := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Nat.zero_mul]
      exact ⟨beginScan,.zero _,beginState⟩
    | succ i ih =>
      intro le
      obtain ⟨v,old,hv⟩ := ih (by omega)
      obtain ⟨v',step,new⟩ := bound_row tour n w o limit size unit (by omega) hv
      exact ⟨v',by simpa only [Nat.succ_mul] using old.trans step,new⟩
  obtain ⟨v,rs,hv⟩ := rows n (Nat.le_refl n)
  let finishPCs : List Nat := [27,37,38]
  let t := follow tour (inputWeight n w) o limit finishPCs v
  have hsize := (hv.natReg 0 (by decide) (by decide)).trans size
  have lastBranch : v.natReg 0 ≤ v.natReg 7 := by simpa only [hsize,hv.row] using Nat.le_refl n
  have h₁ := (hv.realReg 1 (by decide) (by decide) (by decide)).trans one
  have h₃ := (hv.realReg 2 (by decide) (by decide) (by decide)).trans three
  have finishStep : W254.Exec (program tour) (inputWeight n w) o limit 3 v t :=
    follow_sound tour _ o limit finishPCs v (by decide) (by
      simp [finishPCs,aligned,advance,hv.pc,lastBranch])
  refine ⟨t,?_,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · have eq : 1+n*(5+6*n)+3=n*(5+6*n)+4 := by omega
    exact eq ▸ (beginStep.trans rs).trans finishStep
  · exact hv.natReg
  · intro a ha hb hc
    simpa [t,finishPCs,follow,advance,Function.update,ha] using hv.realReg a ha hb hc
  · exact hv.query
  · simp [t,finishPCs,follow,advance,lastBranch]
  · simpa [t,finishPCs,follow,advance,Function.update,inputMagnitude] using hv.total
  · simp [t,finishPCs,follow,advance,Function.update,h₁,h₃,hv.total,inputMagnitude]

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem route_of_list (xs : List Nat) (h : 2 ≤ xs.length) :
    ∃ r : Route Nat, r.vertices = xs := by
  cases xs with
  | nil => simp at h
  | cons a tail =>
    rcases List.eq_nil_or_concat tail with ht | ⟨mid,b,ht⟩
    · simp [ht] at h
    · exact ⟨⟨a,mid,b⟩,by simp [Route.vertices,ht,List.concat_eq_append]⟩

private theorem pathCost_walk (w : Nat → Nat → ℝ) (x : Nat) (xs : List Nat) (y : Nat) :
    pathCost w (x :: (xs ++ [y])) = walkCost w x xs y := by
  induction xs generalizing x with
  | nil => simp [pathCost,walkCost]
  | cons a xs ih =>
    change w x a + pathCost w (a :: (xs ++ [y])) = w x a + walkCost w a xs y
    rw [ih]

theorem pathCost_vertices (w : Nat → Nat → ℝ) (r : Route Nat) :
    pathCost w r.vertices = r.cost w :=
  pathCost_walk w r.start r.middle r.finish

private theorem walk_append (w : Nat → Nat → ℝ) (x : Nat) (l : List Nat)
    (a : Nat) (r : List Nat) (y : Nat) :
    walkCost w x (l ++ (a :: r)) y = walkCost w x l a + walkCost w a r y := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    change w x b + walkCost w b (l ++ (a :: r)) y =
      (w x b + walkCost w b l a) + walkCost w a r y
    rw [ih,add_assoc]

theorem route_ends (r : Route Nat) :
    r.vertices.head? = some r.start ∧ r.vertices.getLast? = some r.finish :=
  ⟨rfl,List.getLast?_concat (l := r.start :: r.middle) (a := r.finish)⟩

private theorem walk_reverse (w : Nat → Nat → ℝ) (symm : ∀ x y, w x y = w y x)
    (x : Nat) (xs : List Nat) (y : Nat) :
    walkCost w y xs.reverse x = walkCost w x xs y := by
  induction xs generalizing x y with
  | nil => exact symm y x
  | cons a xs ih =>
    rw [List.reverse_cons,walk_append]
    change walkCost w y xs.reverse a + w a x = w x a + walkCost w a xs y
    rw [ih,symm a x,add_comm]

theorem pathCost_reverse (w : Nat → Nat → ℝ) (symm : ∀ x y, w x y = w y x)
    (xs : List Nat) : pathCost w xs.reverse = pathCost w xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      obtain ⟨r,hr⟩ := route_of_list (x :: y :: ys) (by simp)
      rw [← hr,pathCost_vertices]
      change pathCost w (r.start :: (r.middle ++ [r.finish])).reverse = r.cost w
      rw [List.reverse_cons,List.reverse_append]
      change pathCost w (r.finish :: (r.middle.reverse ++ [r.start])) = r.cost w
      exact (pathCost_walk w r.finish r.middle.reverse r.start).trans
        (walk_reverse w symm r.start r.middle r.finish)

theorem tourCost_append_swap (w : Nat → Nat → ℝ) (xs ys : List Nat) :
    tourCost w (xs ++ ys) = tourCost w (ys ++ xs) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases ys with
    | nil => simp
    | cons y ys =>
      change walkCost w x (xs ++ (y :: ys)) x = walkCost w y (ys ++ (x :: xs)) y
      rw [walk_append,walk_append,add_comm]

theorem tourCost_prepend_vertices (w : Nat → Nat → ℝ) (symm : ∀ i j, w i j = w j i)
    (a : Nat) (r : Route Nat) : tourCost w (a :: r.vertices) = completion w a r := by
  change w a r.start + walkCost w r.start (r.middle ++ [r.finish]) a =
    (r.cost w + w a r.start) + w a r.finish
  rw [walk_append]
  change w a r.start + (r.cost w + w r.finish a) = (r.cost w + w a r.start) + w a r.finish
  rw [symm r.finish a,← add_assoc,add_comm (w a r.start) (r.cost w)]

theorem cycle_of_optimal_shift (hc : cycleFromPath) (n : Nat) (hn : 3 ≤ n)
    (w : Nat → Nat → ℝ) (symm : ∀ a b, w a b = w b a) (path : List Nat)
    (perm : path.Perm (List.range (n-1)))
    (opt : ∀ s, s.Perm (List.range (n-1)) →
      pathCost (shifted w (fun v => -w (n-1) v)) path ≤
        pathCost (shifted w (fun v => -w (n-1) v)) s) :
    admissibleTour n w ((n-1) :: path) := by
  let a := n-1
  have ha : a+1=n := by dsimp [a]; omega
  have lp : path.length = a := by simpa using perm.length_eq
  obtain ⟨r,hr⟩ := route_of_list path (by dsimp [a] at lp; omega)
  have hp : minimumOn (List.range a) (fun q => q.cost (shifted w (fun v => -w a v))) r := by
    refine ⟨by simpa only [hr] using perm,?_⟩
    intro q hq
    change r.cost _ ≤ q.cost _
    rw [← pathCost_vertices _ r,← pathCost_vertices _ q,hr]
    exact opt q.vertices hq
  have best := (hc (List.range a) w a r).mp hp
  have full : (a :: List.range a).Perm (List.range n) := by
    rw [← ha,List.range_succ]
    exact (List.perm_append_singleton a (List.range a)).symm
  refine ⟨(perm.cons a).trans full,?_⟩
  intro s hs
  have amem : a ∈ s := hs.mem_iff.mpr (List.mem_range.mpr (by omega))
  obtain ⟨l,t,eq⟩ := List.mem_iff_append.mp amem
  have rot : (a :: (t++l)).Perm s := by
    rw [eq]
    exact List.perm_append_comm (l₁ := a::t) (l₂ := l)
  have order : (t++l).Perm (List.range a) :=
    List.Perm.cons_inv ((rot.trans hs).trans full.symm)
  have len : (t++l).length = a := by simpa using order.length_eq
  obtain ⟨q,hq⟩ := route_of_list (t++l) (by dsimp [a] at len; omega)
  have comp := best.2 q (by simpa only [hq] using order)
  rw [← tourCost_prepend_vertices w symm a r,← tourCost_prepend_vertices w symm a q,hr,hq] at comp
  change tourCost w (a :: path) ≤ tourCost w s
  rw [eq,tourCost_append_swap w l (a::t)]
  exact comp

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- Cost optimality after a predecessor has been emitted and the final vertex is fixed. -/
def PinnedOptimal (w : Nat → Nat → ℝ) (a b : Nat) (U t : List Nat) : Prop :=
  t.Perm U ∧ t.getLast? = some b ∧ ∀ s : List Nat,
    s.Perm U → s.getLast? = some b → pathCost w (a :: t) ≤ pathCost w (a :: s)

def PathOptimal (w : Nat → Nat → ℝ) (U t : List Nat) : Prop :=
  t.Perm U ∧ ∀ s : List Nat, s.Perm U → pathCost w t ≤ pathCost w s

private theorem last_cons_nonempty (a : Nat) {s : List Nat} (hs : s ≠ []) :
    (a::s).getLast? = s.getLast? := by
  cases s with
  | nil => contradiction
  | cons b s => rfl

/-- Replacing the un-emitted part by any optimum produces another optimum.
This is the inductive tie-handling step for successive independent oracle answers. -/
theorem extend_pinned {w : Nat → Nat → ℝ} {a b c : Nat} {U V s t : List Nat}
    (prior : PinnedOptimal w a b U (c :: s)) (hs : s ≠ []) (live : V.Perm s)
    (next : PinnedOptimal w c b V t) : PinnedOptimal w a b U (c :: t) := by
  have same : t.Perm s := next.1.trans live
  have ht : t ≠ [] := fun h => hs (List.Perm.nil_eq (h ▸ same)).symm
  have last : s.getLast? = some b := (last_cons_nonempty c hs).symm.trans prior.2.1
  refine ⟨(same.cons c).trans prior.1, (last_cons_nonempty c ht).trans next.2.1, ?_⟩
  intro q hq lastq
  apply le_trans _ (prior.2.2 q hq lastq)
  change w a c + pathCost w (c :: t) ≤ w a c + pathCost w (c :: s)
  exact add_le_add_left (next.2.2 s live.symm last) _

/-- The first unrestricted oracle call supplies both endpoints; the remaining calls
may return any tied optimum with that terminal vertex. -/
theorem extend_first {w : Nat → Nat → ℝ} {a b : Nat} {U V s t : List Nat}
    (prior : PathOptimal w U (a :: s)) (last : s.getLast? = some b) (live : V.Perm s)
    (next : PinnedOptimal w a b V t) : PathOptimal w U (a :: t) := by
  refine ⟨((next.1.trans live).cons a).trans prior.1, ?_⟩
  intro q hq
  exact (next.2.2 s live.symm last).trans (prior.2 q hq)

theorem last_pinned (w : Nat → Nat → ℝ) (a b : Nat) :
    PinnedOptimal w a b [b] [b] := by
  refine ⟨.refl _, rfl, ?_⟩
  intro s hs _
  have eq : s = [b] := List.perm_singleton.mp hs
  subst s
  exact le_rfl

private theorem cost_cons_head (w : Nat → Nat → ℝ) (a x : Nat) (s : List Nat)
    (h : s.head? = some x) : pathCost w (a :: s) = w a x + pathCost w s := by
  cases s with
  | nil => simp at h
  | cons y ys =>
    have eq : y = x := Option.some.inj h
    subst y
    rfl

/-- An arbitrary optimal route returned for the pinned query can be oriented
toward b, yielding the exact minimum incoming-edge objective used in the loop. -/
theorem pinned_answer (hp : endpointStep) {U : List Nat} (hu : U.Nodup)
    (w : Nat → Nat → ℝ) (symm : ∀ i j, w i j = w j i) (a b : Nat) (W : ℝ)
    (hw : 0 ≤ W) (bound : ∀ x y, |w x y| ≤ W)
    (q₀ : Route Nat) (q₀perm : q₀.vertices.Perm U) (q₀end : q₀.endsAt b)
    (r : Route Nat)
    (best : minimumOn U (fun q => q.cost (shifted w (pin w a b
      ((6 * (U.length : ℝ) + 1) * (W + 1))))) r) :
    let oriented := if r.start = b then r.vertices.reverse else r.vertices
    PinnedOptimal w a b U oriented := by
  obtain ⟨ends, cmp⟩ := hp U w a b W hu hw bound q₀ q₀perm q₀end r best
  obtain ⟨rh,rl⟩ := route_ends r
  let oriented := if r.start = b then r.vertices.reverse else r.vertices
  have form : oriented.Perm U ∧ oriented.getLast? = some b ∧
      completion w a r = pathCost w (a :: oriented) + w a b := by
    by_cases hb : r.start = b
    · simp only [oriented,if_pos hb]
      refine ⟨r.vertices.reverse_perm.trans best.1, ?_, ?_⟩
      · simpa [List.getLast?_reverse,hb] using rh
      · rw [cost_cons_head w a r.finish _ (by simpa [List.head?_reverse] using rl),
            pathCost_reverse w symm, pathCost_vertices]
        unfold completion
        rw [hb]
        rw [add_comm (r.cost w + w a b) (w a r.finish), ← add_assoc]
    · have hf : r.finish = b := ends.resolve_left hb
      simp only [oriented,if_neg hb]
      refine ⟨best.1, by simpa [hf] using rl, ?_⟩
      rw [cost_cons_head w a r.start _ rh,pathCost_vertices]
      unfold completion
      rw [hf]
      rw [add_comm (r.cost w) (w a r.start)]
  refine ⟨form.1,form.2.1,?_⟩
  intro s hs last
  have len : 2 ≤ s.length := by
    have e := hs.trans best.1.symm
    have eq := e.length_eq
    simp [Route.vertices] at eq
    omega
  obtain ⟨q,hq⟩ := route_of_list s len
  have qperm : q.vertices.Perm U := hq.symm ▸ hs
  obtain ⟨qh,ql⟩ := route_ends q
  rw [hq] at qh ql
  have qe : q.finish = b := Option.some.inj (ql.symm.trans last)
  have hle := cmp q qperm (Or.inr qe)
  have cost : completion w a q = pathCost w (a :: s) + w a b := by
    rw [cost_cons_head w a q.start _ qh, ← hq,pathCost_vertices]
    unfold completion
    rw [qe]
    rw [add_comm (q.cost w) (w a q.start)]
  rw [form.2.2,cost] at hle
  exact le_of_add_le_add_right hle

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem pathCost_map (w : Nat → Nat → ℝ) (f : Nat → Nat) (t : List Nat) :
    pathCost w (t.map f) = pathCost (fun i j => w (f i) (f j)) t := by
  match t with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys =>
    change w (f x) (f y) + pathCost w ((y::ys).map f) =
      w (f x) (f y) + pathCost (fun i j => w (f i) (f j)) (y::ys)
    rw [pathCost_map w f (y::ys)]

theorem pathCost_congr_on (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i ∈ t, ∀ j ∈ t, w i j = w' i j) : pathCost w t = pathCost w' t := by
  match t with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys =>
    change w x y + pathCost w (y::ys) = w' x y + pathCost w' (y::ys)
    rw [agree x (by simp) y (by simp), pathCost_congr_on w w' (y::ys)
      (fun i hi j hj => agree i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))]

theorem pathCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ) {t : List Nat}
    (order : t.Perm (List.range k)) (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    pathCost w t = pathCost w' t :=
  pathCost_congr_on w w' t (fun i hi j hj =>
    agree i j (List.mem_range.mp (order.mem_iff.mp hi)) (List.mem_range.mp (order.mem_iff.mp hj)))

theorem admissiblePath_congr {k : Nat} (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    admissiblePath k w t ↔ admissiblePath k w' t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [← pathCost_congr_range w w' h.1 agree,← pathCost_congr_range w w' hs agree]
    exact h.2 s hs
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [pathCost_congr_range w w' h.1 agree,pathCost_congr_range w w' hs agree]
    exact h.2 s hs

theorem undirected_agree_on_range {k : Nat} (w w' : Nat → Nat → ℝ)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) (i j : Nat) (hi : i < k) (hj : j < k) :
    undirected w i j = undirected w' i j :=
  agree _ _ (Nat.lt_of_le_of_lt (Nat.min_le_left i j) hi) (Nat.max_lt.mpr ⟨hi,hj⟩)

theorem relabel_optimal {k : Nat} (U : List Nat) (len : U.length = k)
    (nodup : U.Nodup) (w : Nat → Nat → ℝ) (symm : ∀ i j, w i j = w j i)
    (t : List Nat) (h : admissiblePath k
      (undirected (fun i j => w (U[i]?.getD 0) (U[j]?.getD 0))) t) :
    (t.map (fun i => U[i]?.getD 0)).Perm U ∧
      ∀ s, s.Perm U → pathCost w (t.map (fun i => U[i]?.getD 0)) ≤ pathCost w s := by
  let f := fun i : Nat => U[i]?.getD 0
  let g := fun v : Nat => U.idxOf v
  have rangeMap : (List.range k).map f = U := by
    apply List.ext_getElem (by simp [len])
    intro i hi hu
    simp only [List.getElem_map,List.getElem_range,f,List.getElem?_eq_getElem hu,Option.getD_some]
  have rightInv (i : Nat) (hi : i ∈ List.range k) : g (f i) = i := by
    have hl : i < U.length := len ▸ List.mem_range.mp hi
    simpa only [f,g,List.getElem?_eq_getElem hl,Option.getD_some] using nodup.idxOf_getElem i hl
  have leftInv (v : Nat) (hv : v ∈ U) : f (g v) = v := by
    have hl := List.idxOf_lt_length_of_mem hv
    simpa only [f,g,List.getElem?_eq_getElem hl,Option.getD_some] using List.getElem_idxOf hl
  have labels : U.map g = List.range k := by
    calc
      U.map g = ((List.range k).map f).map g := congrArg (List.map g) rangeMap.symm
      _ = (List.range k).map id := by
        rw [List.map_map]
        exact List.map_congr_left rightInv
      _ = _ := List.map_id _
  have weights : undirected (fun i j => w (f i) (f j)) = fun i j => w (f i) (f j) := by
    funext i j
    rcases Nat.le_total i j with hle | hle
    · simp only [undirected,Nat.min_eq_left hle,Nat.max_eq_right hle]
    · simpa only [undirected,Nat.min_eq_right hle,Nat.max_eq_left hle] using symm (f j) (f i)
  refine ⟨?_,?_⟩
  · change (t.map f).Perm U
    rw [← rangeMap]
    exact h.1.map f
  · intro s hs
    have back : (s.map g).map f = s := by
      calc
        _ = s.map id := by
          rw [List.map_map]
          exact List.map_congr_left (fun v hv => leftInv v (hs.mem_iff.mp hv))
        _ = _ := List.map_id _
    have order : (s.map g).Perm (List.range k) := labels ▸ hs.map g
    have le := h.2 (s.map g) order
    change pathCost (undirected (fun i j => w (f i) (f j))) t ≤
      pathCost (undirected (fun i j => w (f i) (f j))) (s.map g) at le
    rw [weights,← pathCost_map w f t,← pathCost_map w f (s.map g),back] at le
    exact le

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

abbrev labelAt (U : List Nat) (i : Nat) : Nat := U[i]?.getD 0

/-- The query buffer is constrained only in the square that has actually been loaded. -/
def MatrixFor (U : List Nat) (q h : Nat → Nat → ℝ) : Prop :=
  ∀ i j, i < U.length → j < U.length → q i j = h (labelAt U i) (labelAt U j)

/-- An arbitrary legal implementation of the endpoint oracle gives an optimal
route on the original labels, with both returned indices in the active array. -/
theorem oracle_route (oracle : EdgeOracle) (valid : validEndpoints oracle)
    (U : List Nat) (hu : U.Nodup) (hk : 2 ≤ U.length)
    (q h : Nat → Nat → ℝ) (hs : ∀ i j, h i j = h j i) (mat : MatrixFor U q h) :
    let ans := oracle U.length q
    ans.1 < U.length ∧ ans.2 < U.length ∧ ∃ r : Route Nat,
      r.start = labelAt U ans.1 ∧ r.finish = labelAt U ans.2 ∧
      minimumOn U (fun t => t.cost h) r := by
  dsimp only
  obtain ⟨t, best, first, last⟩ := valid U.length q hk
  have contains_first := List.mem_of_head? first
  have contains_last := List.mem_of_getLast? last
  have iLt := List.mem_range.mp (best.1.mem_iff.mp (contains_first : _ ∈ t))
  have jLt := List.mem_range.mp (best.1.mem_iff.mp (contains_last : _ ∈ t))
  refine ⟨iLt,jLt,?_⟩
  let f := labelAt U
  let h' := fun i j => h (f i) (f j)
  have same := admissiblePath_congr (undirected q) (undirected h') t
    (undirected_agree_on_range q h' mat)
  have opt := relabel_optimal U rfl hu h hs t (same.mp best)
  have size : 2 ≤ (t.map f).length := by
    have len := opt.1.length_eq
    rw [len]
    exact hk
  obtain ⟨r,hr⟩ := route_of_list (t.map f) size
  obtain ⟨rhead,rlast⟩ := route_ends r
  rw [hr,List.head?_map,first] at rhead
  rw [hr,List.getLast?_map,last] at rlast
  refine ⟨r,(Option.some.inj rhead).symm,(Option.some.inj rlast).symm,?_⟩
  refine ⟨hr.symm ▸ opt.1,?_⟩
  intro s perm
  have le := opt.2 s.vertices perm
  change pathCost h (t.map f) ≤ pathCost h s.vertices at le
  rwa [← hr,pathCost_vertices,pathCost_vertices] at le

theorem symmetric_shifted (h : Nat → Nat → ℝ) (symm : ∀ i j, h i j = h j i)
    (p : Nat → ℝ) (i j : Nat) : shifted h p i j = shifted h p j i := by
  unfold shifted
  rw [symm i j,add_assoc,add_comm (p i) (p j),← add_assoc]

/-- The physical selector at PC 92 emits the endpoint opposite the persistent terminal. -/
theorem oracle_pinned (oracle : EdgeOracle) (valid : validEndpoints oracle) (hp : endpointStep)
    (U : List Nat) (hu : U.Nodup) (hk : 2 ≤ U.length)
    (w : Nat → Nat → ℝ) (symm : ∀ i j, w i j = w j i)
    (a b : Nat) (W : ℝ) (hw : 0 ≤ W) (bound : ∀ x y, |w x y| ≤ W)
    (seed : Route Nat) (seedPerm : seed.vertices.Perm U) (seedEnd : seed.endsAt b)
    (q : Nat → Nat → ℝ) (mat : MatrixFor U q
        (shifted w (pin w a b ((6 * (U.length : ℝ) + 1) * (W + 1))))) :
    let ans := oracle U.length q
    let selected := if labelAt U ans.1 = b then ans.2 else ans.1
    selected < U.length ∧ ∃ s, PinnedOptimal w a b U (labelAt U selected :: s) := by
  dsimp only
  obtain ⟨hi,hj,r,first,last,best⟩ :=
    oracle_route oracle valid U hu hk q _ (symmetric_shifted w symm _) mat
  have cert := pinned_answer hp hu w symm a b W hw bound seed seedPerm seedEnd r best
  obtain ⟨rh,rl⟩ := route_ends r
  by_cases hb : labelAt U (oracle U.length q).1 = b
  · have rb := first.trans hb
    simp only [if_pos hb]
    simp only [if_pos rb] at cert
    have hd : r.vertices.reverse.head? = some (labelAt U (oracle U.length q).2) := by
      rw [List.head?_reverse,rl,last]
    obtain ⟨s,eq⟩ := List.head?_eq_some_iff.mp hd
    exact ⟨hj,s,eq ▸ cert⟩
  · have rb : r.start ≠ b := fun h => hb (first.symm.trans h)
    simp only [if_neg hb]
    simp only [if_neg rb] at cert
    rw [first] at rh
    obtain ⟨s,eq⟩ := List.head?_eq_some_iff.mp rh
    exact ⟨hi,s,eq ▸ cert⟩

end OMA.TspRecovery

namespace OMA.TspRecovery

/-- The label buffer after swapping the selected slot with the last valid slot. -/
def swapSlots (U : List Nat) (i : Nat) : List Nat :=
  let last := U.length - 1
  (U.set i (U[last]?.getD 0)).set last (U[i]?.getD 0)

/-- The new active buffer, after the selected slot is filled and the size decreases. -/
def swapErase (U : List Nat) (i : Nat) : List Nat := (swapSlots U i).dropLast

@[simp] theorem swapSlots_length (U : List Nat) (i : Nat) : (swapSlots U i).length = U.length := by
  simp [swapSlots]

@[simp] theorem swapErase_length (U : List Nat) (i : Nat) :
    (swapErase U i).length = U.length - 1 := by simp [swapErase]

theorem swapSlots_perm {U : List Nat} {i : Nat} (hi : i < U.length) :
    (swapSlots U i).Perm U := by
  have last : U.length - 1 < U.length := by omega
  simpa only [swapSlots, List.getElem?_eq_getElem last, List.getElem?_eq_getElem hi,
    Option.getD_some] using List.set_set_perm hi last

theorem swapSlots_last {U : List Nat} {i : Nat} (hi : i < U.length) :
    (swapSlots U i).getLast? = some (U[i]?.getD 0) := by
  have last : U.length - 1 < (U.set i (U[U.length-1]?.getD 0)).length := by
    simp only [List.length_set]
    omega
  rw [List.getLast?_eq_getElem?, swapSlots_length]
  exact List.getElem?_set_self last

theorem swapErase_cons_perm {U : List Nat} {i : Nat} (hi : i < U.length) :
    ((U[i]?.getD 0) :: swapErase U i).Perm U := by
  obtain ⟨ys, repr⟩ := List.getLast?_eq_some_iff.mp (swapSlots_last hi)
  have hperm := swapSlots_perm hi
  rw [repr] at hperm
  rw [swapErase, repr, List.dropLast_concat]
  exact (List.perm_append_singleton _ _).symm.trans hperm

theorem swapErase_perm_tail {U s : List Nat} {i : Nat} (hi : i < U.length)
    (hs : ((U[i]?.getD 0)::s).Perm U) : s.Perm (swapErase U i) :=
  List.Perm.cons_inv (hs.trans (swapErase_cons_perm hi).symm)

theorem swapErase_nodup {U : List Nat} {i : Nat} (hi : i < U.length)
    (hn : U.Nodup) : (swapErase U i).Nodup :=
  (List.nodup_cons.mp ((swapErase_cons_perm hi).nodup_iff.mpr hn)).2

theorem swapErase_selected_not_mem {U : List Nat} {i : Nat} (hi : i < U.length)
    (hn : U.Nodup) : U[i]?.getD 0 ∉ swapErase U i :=
  (List.nodup_cons.mp ((swapErase_cons_perm hi).nodup_iff.mpr hn)).1

theorem swapErase_read (U : List Nat) (i j : Nat) (hj : j < U.length - 1) :
    (swapErase U i)[j]?.getD 0 =
      if j = i then U[U.length - 1]?.getD 0 else U[j]?.getD 0 := by
  have hne : U.length - 1 ≠ j := by omega
  have jbound : j < U.length := by omega
  simp only [swapErase, List.getElem?_dropLast, swapSlots_length, if_pos hj]
  simp only [swapSlots, List.getElem?_set_ne hne]
  by_cases eq : j = i
  · subst i
    simp [List.getElem?_set_self jbound]
  · simp [eq, List.getElem?_set_ne (Ne.symm eq)]

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- A sequence of selections after the first endpoint has been emitted. Each
query may make its own choice among optimal paths on the current active set. -/
inductive TailTrace (w : Nat → Nat → ℝ) (b : Nat) : Nat → List Nat → List Nat → Prop where
  | single (a : Nat) : TailTrace w b a [b] [b]
  | take {a : Nat} {U t : List Nat} (i : Nat) (hi : i < U.length) (hk : 2 ≤ U.length)
      (answer : ∃ s, PinnedOptimal w a b U (labelAt U i :: s))
      (next : TailTrace w b (labelAt U i) (swapErase U i) t) :
      TailTrace w b a U (labelAt U i :: t)

theorem TailTrace.optimal {w : Nat → Nat → ℝ} {b a : Nat} {U t : List Nat}
    (trace : TailTrace w b a U t) : PinnedOptimal w a b U t := by
  induction trace with
  | single a => exact last_pinned w a b
  | @take a U t i hi hk answer next ih =>
    obtain ⟨s,best⟩ := answer
    have hs : s ≠ [] := by
      intro e
      have len := best.1.length_eq
      rw [e] at len
      simp only [List.length_cons,List.length_nil] at len
      omega
    exact extend_pinned best hs (swapErase_perm_tail hi best.1).symm ih

theorem first_query (oracle : EdgeOracle) (valid : validEndpoints oracle)
    (U : List Nat) (hu : U.Nodup) (hk : 2 ≤ U.length)
    (q w : Nat → Nat → ℝ) (symm : ∀ i j, w i j=w j i) (mat : MatrixFor U q w) :
    let ans := oracle U.length q
    ans.1 < U.length ∧ ans.2 < U.length ∧ ∃ s,
      PathOptimal w U (labelAt U ans.1 :: s) ∧ s.getLast?=some (labelAt U ans.2) := by
  dsimp only
  obtain ⟨hi,hj,r,hf,hl,best⟩ := oracle_route oracle valid U hu hk q w symm mat
  refine ⟨hi,hj,r.middle++[r.finish],?_,?_⟩
  · rw [← hf]
    change PathOptimal w U r.vertices
    refine ⟨best.1,?_⟩
    intro s hs
    have len := hs.length_eq
    obtain ⟨z,hz⟩ := route_of_list s (by rw [len]; exact hk)
    rw [← hz,pathCost_vertices,pathCost_vertices]
    exact best.2 z (hz.symm ▸ hs)
  · simp [hl]

theorem recover_first {w : Nat → Nat → ℝ} {U s t : List Nat} {i b : Nat}
    (hi : i < U.length) (first : PathOptimal w U (labelAt U i :: s))
    (last : s.getLast?=some b) (trace : TailTrace w b (labelAt U i) (swapErase U i) t) :
    PathOptimal w U (labelAt U i :: t) :=
  extend_first first last (swapErase_perm_tail hi first.1).symm trace.optimal

theorem seed_from_previous {U s : List Nat} {b : Nat} (hk : 2 ≤ U.length)
    (live : s.Perm U) (terminal : s.getLast?=some b) :
    ∃ r : Route Nat, r.vertices.Perm U ∧ r.endsAt b := by
  obtain ⟨r,hr⟩ := route_of_list s (by rw [live.length_eq]; exact hk)
  obtain ⟨_,last⟩ := route_ends r
  rw [hr] at last
  exact ⟨r,hr.symm ▸ live,Or.inr (Option.some.inj (last.symm.trans terminal))⟩

/-- If the physical deletion leaves only one active label, that label is
the preserved endpoint of the oracle witness. -/
theorem singleton_terminal {x b : Nat} {s : List Nat}
    (live : s.Perm [x]) (last : s.getLast?=some b) : x=b := by
  have e := List.perm_singleton.mp live
  subst s
  exact Option.some.inj last

end OMA.TspRecovery

namespace OMA.TspRecovery

/-- A query identifies a first vertex of an optimum, possibly after reversing
the oracle's witness so that it has the saved terminal as its final vertex. -/
def RoundChoice (w : Nat → Nat → ℝ) (first : Bool) (a b : Nat) (U : List Nat)
    (i terminal : Nat) : Prop :=
  if first then ∃ suffix, PathOptimal w U (labelAt U i :: suffix) ∧ suffix.getLast?=some terminal
  else terminal=b ∧ ∃ suffix, PinnedOptimal w a b U (labelAt U i :: suffix)

def TerminalSeed (b : Nat) (U : List Nat) : Prop :=
  ∃ t : List Nat, t.Perm U ∧ t.getLast?=some b

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627


@[local simp] private theorem matrixStepsEqFollowNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    follow tour w o limit [] s=s := rfl
@[local simp] private theorem matrixStepsEqFollowCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    follow tour w o limit (p::ps) s=follow tour w o limit ps (advance (codeAt tour p) s w o limit) := rfl
@[local simp] private theorem matrixStepsEqAlignNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    aligned tour w o limit [] s ↔ True := Iff.rfl
@[local simp] private theorem matrixStepsEqAlignCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    aligned tour w o limit (p::ps) s ↔ s.pc=p ∧ aligned tour w o limit ps (advance (codeAt tour p) s w o limit) := Iff.rfl
@[local simp] private theorem matrixStepsEqUpdate {A B : Type} [DecidableEq A] (f : A → B) (a : A) (v : B) (x : A) :
    Function.update f a v x=(if x=a then v else f x) := by
  by_cases e : x=a
  · subst x
    simp
  · simp [Function.update_of_ne e,e]
@[local simp] private theorem matrixStepsEqAdvance (c : Instruction) (s : Registers) (w : Nat → Nat → ℝ)
    (oracle : EdgeOracle) (limit : Nat) : advance c s w oracle limit = (
  let step := {s with pc := s.pc + 1}
  let nput := fun out v => {step with natReg := Function.update s.natReg out v}
  let rput := fun (out : ℕ) (v : ℝ) => {step with realReg := Function.update s.realReg out v}
  let nr := s.natReg
  let rr := s.realReg
  match c with
  | .nset out v => nput out v
  | .nplus out a b => nput out (nr a + nr b)
  | .nminus out a b => nput out (nr a - nr b)
  | .nload out addr => nput out (nr (nr addr))
  | .nstore addr src => nput (nr addr) (nr src)
  | .rconst out v => rput out v
  | .rplus out a b => rput out (rr a + rr b)
  | .rminus out a b => rput out (rr a - rr b)
  | .rtimes out a b => rput out (rr a * rr b)
  | .rdiv out a b => rput out (rr a / rr b)
  | .rload out addr => rput out (rr (nr addr))
  | .rstore addr src => rput (nr addr) (rr src)
  | .readWeight out i j => rput out (undirected w (nr i) (nr j))
  | .queryEntry i j src => {step with query := Function.update s.query (nr i,nr j) (rr src)}
  | .ask size outA outB =>
    let ans := oracle (min limit (nr size)) (fun i j => s.query (i,j))
    {step with natReg := Function.update (Function.update nr outA ans.1) outB ans.2}
  | .branchN a b yes no => {s with pc := if nr a ≤ nr b then yes else no}
  | .branchR a b yes no => {s with pc := if rr a ≤ rr b then yes else no}
  ) := rfl


private theorem boundedList (pcs : List Nat) (ok : pcs.all (fun i => decide (i < 217))=true) :
    ∀ i∈pcs, i < 217 := fun i hi => of_decide_eq_true (List.all_eq_true.mp ok i hi)

theorem outer_final (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=39) (g : s.natReg 6 ≤ s.natReg 2) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=109} := by
  let pcs : List Nat := [39]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=109} := by
    simp_all [pcs]
  exact done ▸ h

theorem outer_more (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=39) (g : ¬ s.natReg 6 ≤ s.natReg 2) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=40} := by
  let pcs : List Nat := [39]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=40} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_start (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=40)  :
    W254.Exec (program tour) w o limit 4 s
      {s with pc:=44, natReg:=Function.update s.natReg 7 0, realReg :=Function.update s.realReg 6 ((s.realReg 7*s.realReg 3+s.realReg 1)*s.realReg 4)} := by
  let pcs : List Nat := [40,41,42,43]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=44, natReg:=Function.update s.natReg 7 0, realReg :=Function.update s.realReg 6 ((s.realReg 7*s.realReg 3+s.realReg 1)*s.realReg 4)} := by
    simp_all [pcs]
    funext r
    by_cases eq : r=6 <;> simp [Function.update,eq]
  exact done ▸ h

theorem matrix_rows_done (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=44) (g : s.natReg 6 ≤ s.natReg 7) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=83} := by
  let pcs : List Nat := [44]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=83} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_row_begin (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=44) (g : ¬ s.natReg 6 ≤ s.natReg 7) (base : 32 ≤ s.natReg 4) :
    W254.Exec (program tour) w o limit 4 s
      {s with pc:=48, natReg :=Function.update (Function.update (Function.update s.natReg 9 (s.natReg 4+s.natReg 7)) 10 (s.natReg (s.natReg 4+s.natReg 7))) 8 0} := by
  have addr : s.natReg 4+s.natReg 7 ≠ 9 := by omega
  let pcs : List Nat := [44,45,46,47]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=48, natReg :=Function.update (Function.update (Function.update s.natReg 9 (s.natReg 4+s.natReg 7)) 10 (s.natReg (s.natReg 4+s.natReg 7))) 8 0} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_cols_done (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=48) (g : s.natReg 6 ≤ s.natReg 8) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=81} := by
  let pcs : List Nat := [48]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=81} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_col_begin (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=48) (g : ¬ s.natReg 6 ≤ s.natReg 8) :
    W254.Exec (program tour) w o limit 1 s
      {s with pc:=49} := by
  let pcs : List Nat := [48]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=49} := by
    simp_all [pcs]
  exact done ▸ h

theorem matrix_row_next (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=81)  :
    W254.Exec (program tour) w o limit 2 s
      {s with pc:=44, natReg:=Function.update s.natReg 7 (s.natReg 7+s.natReg 2)} := by
  let pcs : List Nat := [81,82]
  have h := follow_sound tour w o limit pcs s (boundedList pcs (by decide))
    (by simp_all [pcs])
  have done : follow tour w o limit pcs s = {s with pc:=44, natReg:=Function.update s.natReg 7 (s.natReg 7+s.natReg 2)} := by
    simp_all [pcs]
  exact done ▸ h

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

def machineEffective (s : Registers) (w : Nat → Nat → ℝ) (x y : Nat) : ℝ :=
  if s.natReg 20 ≤ s.natReg 1 then undirected w x y else
    undirected w x y - undirected w (s.natReg 3) x - undirected w (s.natReg 3) y

def machineCell (s : Registers) (w : Nat → Nat → ℝ) : ℝ :=
  let x := s.natReg 10
  let y := s.natReg (s.natReg 4+s.natReg 8)
  let e := machineEffective s w
  if s.natReg 19 ≤ s.natReg 1 then
    let v := e x y - e (s.natReg 16) x - e (s.natReg 16) y
    (v + (if x=s.natReg 15 then s.realReg 6 else 0)) +
      (if y=s.natReg 15 then s.realReg 6 else 0)
  else e x y

def CellFinished (s t : Registers) (w : Nat → Nat → ℝ) : Prop :=
  t.pc = 48 ∧ t.natReg 8 = s.natReg 8 + s.natReg 2 ∧
  t.query = Function.update s.query (s.natReg 7,s.natReg 8) (machineCell s w) ∧
  (∀ r, r≠8 → r≠9 → r≠11 → t.natReg r=s.natReg r) ∧
  (∀ r, r < 8 → t.realReg r=s.realReg r)

def DidCell (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) : Prop :=
  ∃ k ≤ 32, ∃ t, W254.Exec (program tour) w o limit k s t ∧ CellFinished s t w

private theorem pcLtOfChecked (pcs : List Nat) (h : pcs.all (fun i => decide (i < 217))=true) :
    ∀ i∈pcs, i < 217 := fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_0_xx_xx (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : ¬ s.natReg 19 ≤ s.natReg 1)
    : DidCell tour w o limit s := by
  let pcs : List Nat := [49,50,51,52,57,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_lt_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_lt_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_lt_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_eq_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,74,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_eq_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,74,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_eq_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,73,74,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_gt_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_gt_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_0_1_gt_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,57,58,59,64,65,70,71,72,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_0_xx_xx (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : ¬ s.natReg 19 ≤ s.natReg 1)
    : DidCell tour w o limit s := by
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_lt_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_lt_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_lt_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 < s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_eq_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_eq_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_eq_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 = s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_gt_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) < s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,75,76,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_gt_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) = s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,75,76,77,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem cell_1_1_gt_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers)
    (pc : s.pc=49) (addr : s.natReg 4+s.natReg 8 ≠ 9)
    (mode : ¬ s.natReg 20 ≤ s.natReg 1) (pinning : s.natReg 19 ≤ s.natReg 1)
    (left : s.natReg 10 > s.natReg 15) (right : s.natReg (s.natReg 4+s.natReg 8) > s.natReg 15)
    : DidCell tour w o limit s := by
  have : ¬ s.natReg 10 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg 10 := by omega
  have : s.natReg 10 ≠ s.natReg 15 := by omega
  have : ¬ s.natReg (s.natReg 4+s.natReg 8) ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ s.natReg (s.natReg 4+s.natReg 8) := by omega
  have : s.natReg (s.natReg 4+s.natReg 8) ≠ s.natReg 15 := by omega
  let pcs : List Nat := [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,75,78,79,80]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (pcLtOfChecked pcs (by decide))
    simp_all [pcs,aligned,advance,Function.update]
  · refine ⟨?_,?_,?_,?_,?_⟩
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update]
    · simp_all [pcs,follow,advance,Function.update,machineCell,machineEffective]
    · intro r r8 r9 r11
      simp_all [pcs,follow,advance,Function.update]
    · intro r small
      have nr8 : r≠8 := by omega
      have nr9 : r≠9 := by omega
      have nr10 : r≠10 := by omega
      have nr11 : r≠11 := by omega
      simp_all [pcs,follow,advance,Function.update]

theorem matrix_cell (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=49) (base : 32 ≤ s.natReg 4) : DidCell tour w o limit s := by
  have addr : s.natReg 4+s.natReg 8 ≠ 9 := by omega
  by_cases mode : s.natReg 20 ≤ s.natReg 1
  · by_cases pinning : s.natReg 19 ≤ s.natReg 1
    · rcases Nat.lt_trichotomy (s.natReg 10) (s.natReg 15) with left | left | left
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_0_1_lt_lt tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_lt_eq tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_lt_gt tour w o limit s pc addr mode pinning left right
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_0_1_eq_lt tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_eq_eq tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_eq_gt tour w o limit s pc addr mode pinning left right
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_0_1_gt_lt tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_gt_eq tour w o limit s pc addr mode pinning left right
        · exact cell_0_1_gt_gt tour w o limit s pc addr mode pinning left right
    · exact cell_0_0_xx_xx tour w o limit s pc addr mode pinning
  · by_cases pinning : s.natReg 19 ≤ s.natReg 1
    · rcases Nat.lt_trichotomy (s.natReg 10) (s.natReg 15) with left | left | left
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_1_1_lt_lt tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_lt_eq tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_lt_gt tour w o limit s pc addr mode pinning left right
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_1_1_eq_lt tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_eq_eq tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_eq_gt tour w o limit s pc addr mode pinning left right
      · rcases Nat.lt_trichotomy (s.natReg (s.natReg 4+s.natReg 8)) (s.natReg 15) with right | right | right
        · exact cell_1_1_gt_lt tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_gt_eq tour w o limit s pc addr mode pinning left right
        · exact cell_1_1_gt_gt tour w o limit s pc addr mode pinning left right
    · exact cell_1_0_xx_xx tour w o limit s pc addr mode pinning

end OMA.TspRecovery

namespace W254
universe u v
variable {I : Type u} {S : Type v} {prog : List I} {pc : S → Nat} {step : I → S → S}

/-- An iteration may use fewer than the bound and can decrease its variant by more than one. -/
theorem Steps.bounded_loop (invariant stop : S → Prop) (variant : S → Nat) (cost : Nat)
    (iter : ∀ s, invariant s → ¬stop s →
      ∃ k t, Steps prog pc step k s t ∧ k ≤ cost ∧ invariant t ∧ variant t < variant s)
    (s : S) (initial : invariant s) :
    ∃ k t, Steps prog pc step k s t ∧ k ≤ variant s*cost ∧ invariant t ∧ stop t := by
  classical
  have aux : ∀ fuel s, variant s ≤ fuel → invariant s →
      ∃ k t, Steps prog pc step k s t ∧ k ≤ fuel*cost ∧ invariant t ∧ stop t := by
    intro fuel
    induction fuel with
    | zero =>
      intro s cap good
      by_cases hs : stop s
      · exact ⟨0,s,.zero _,Nat.zero_le _,good,hs⟩
      · obtain ⟨_,_,_,_,_,less⟩ := iter s good hs
        omega
    | succ fuel ih =>
      intro s cap good
      by_cases hs : stop s
      · exact ⟨0,s,.zero _,Nat.zero_le _,good,hs⟩
      · obtain ⟨k,t,first,price,good',less⟩ := iter s good hs
        obtain ⟨j,z,last,budget,inv,done⟩ := ih t (by omega) good'
        refine ⟨k+j,z,first.trans last,?_,inv,done⟩
        rw [Nat.succ_mul]
        omega
  exact aux _ s (Nat.le_refl _) initial

theorem Steps.then_bounded {a b : Nat} {s : S} {middle final : S → Prop}
    (first : ∃ k t, Steps prog pc step k s t ∧ k ≤ a ∧ middle t)
    (next : ∀ t, middle t → ∃ j u, Steps prog pc step j t u ∧ j ≤ b ∧ final u) :
    ∃ k u, Steps prog pc step k s u ∧ k ≤ a+b ∧ final u := by
  obtain ⟨k,t,trace,h,inv⟩ := first
  obtain ⟨j,u,tail,h',done⟩ := next t inv
  exact ⟨k+j,u,trace.trans tail,Nat.add_le_add h h',done⟩

end W254

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- The loop reads the active labels and all controls from a stable register frame. -/
structure MatrixFrame (start s : Registers) : Prop where
  nat : ∀ r, r≠7 → r≠8 → r≠9 → r≠10 → r≠11 → s.natReg r=start.natReg r
  real : ∀ r, r < 8 → s.realReg r=start.realReg r

theorem MatrixFrame.refl (s : Registers) : MatrixFrame s s :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem MatrixFrame.trans {s t u : Registers} (a : MatrixFrame s t) (b : MatrixFrame t u) :
    MatrixFrame s u :=
  ⟨fun i h1 h2 h3 h4 h5 => (b.nat i h1 h2 h3 h4 h5).trans (a.nat i h1 h2 h3 h4 h5),
   fun i h => (b.real i h).trans (a.real i h)⟩

theorem MatrixFrame.high {s t : Registers} (f : MatrixFrame s t) (r : Nat) (hr : 32 ≤ r) :
    t.natReg r=s.natReg r := f.nat r (by omega) (by omega) (by omega) (by omega) (by omega)

def matrixValue (s : Registers) (w : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  let x := s.natReg (s.natReg 4+i)
  let y := s.natReg (s.natReg 4+j)
  let e := machineEffective s w
  if s.natReg 19 ≤ s.natReg 1 then
    let v := e x y - e (s.natReg 16) x - e (s.natReg 16) y
    (v+(if x=s.natReg 15 then s.realReg 6 else 0))+(if y=s.natReg 15 then s.realReg 6 else 0)
  else e x y

theorem cell_value_eq {start s : Registers} (w : Nat → Nat → ℝ) (frame : MatrixFrame start s)
    (large : 32 ≤ start.natReg 4) (i j : Nat)
    (row : s.natReg 10=start.natReg (start.natReg 4+i)) (col : s.natReg 8=j) :
    machineCell s w=matrixValue start w i j := by
  have base := frame.nat 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have mem := frame.high (start.natReg 4+j) (by omega)
  have ctrl (r : Nat) (hi : r < 7 ∨ 11 < r) : s.natReg r=start.natReg r :=
    frame.nat r (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [machineCell,matrixValue,machineEffective,row,col,base,mem,
    ctrl 1 (by decide),ctrl 3 (by decide),ctrl 15 (by decide),ctrl 16 (by decide),
    ctrl 19 (by decide),ctrl 20 (by decide),frame.real 6 (by decide)]

def GridBefore (i j a b : Nat) : Prop := a < i ∨ a=i ∧ b < j

structure ColInv (start : Registers) (w : Nat → Nat → ℝ) (row : Nat) (s : Registers) : Prop where
  pc : s.pc=48
  frame : MatrixFrame start s
  rowIndex : s.natReg 7=row
  value : s.natReg 10=start.natReg (start.natReg 4+row)
  column_bound : s.natReg 8 ≤ start.natReg 6
  previous : ∀ a b, a < start.natReg 6 → b < start.natReg 6 → GridBefore row (s.natReg 8) a b →
    s.query (a,b)=matrixValue start w a b

theorem fill_columns (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (start s : Registers) (row : Nat) (large : 32 ≤ start.natReg 4) (unit : start.natReg 2=1)
    (initial : ColInv start w row s) :
    ∃ ticks t, W254.Exec (program tour) w o limit ticks s t ∧
      ticks ≤ (start.natReg 6-s.natReg 8)*33 ∧ ColInv start w row t ∧ t.natReg 8=start.natReg 6 := by
  apply W254.Steps.bounded_loop (ColInv start w row) (fun t => t.natReg 8=start.natReg 6)
    (fun t => start.natReg 6-t.natReg 8) 33 _ s initial
  intro z inv notDone
  have k := inv.frame.nat 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have one := inv.frame.nat 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have base := inv.frame.nat 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have upper := inv.column_bound
  have first := matrix_col_begin tour w o limit z inv.pc (by omega)
  let u := {z with pc:=49}
  have toU : MatrixFrame start u := ⟨inv.frame.nat,inv.frame.real⟩
  have correct := cell_value_eq w (s:=u) (start:=start) toU large row (z.natReg 8) inv.value rfl
  obtain ⟨p,hp,t,trace,atpc,inc,write,preserve,rr⟩ :=
    matrix_cell tour w o limit u rfl (show 32 ≤ z.natReg 4 by omega)
  change t.natReg 8=z.natReg 8+z.natReg 2 at inc
  change t.query=Function.update z.query (z.natReg 7,z.natReg 8) (machineCell u w) at write
  rw [inv.rowIndex,correct] at write
  have keep : MatrixFrame z t :=
    ⟨fun r _ r8 r9 _ r11 => preserve r r8 r9 r11,rr⟩
  refine ⟨1+p,t,first.trans trace,by omega,⟨atpc,inv.frame.trans keep,?_,?_,by omega,?_⟩,by omega⟩
  · exact (preserve 7 (by decide) (by decide) (by decide)).trans inv.rowIndex
  · exact (preserve 10 (by decide) (by decide) (by decide)).trans inv.value
  · intro a b ha hb done
    rw [write]
    by_cases hit : (a,b)=(row,z.natReg 8)
    · have ea := congrArg Prod.fst hit
      have eb := congrArg Prod.snd hit
      change a=row at ea
      change b=z.natReg 8 at eb
      subst a
      subst b
      exact Function.update_self ..
    · rw [Function.update_of_ne hit]
      apply inv.previous a b ha hb
      unfold GridBefore at done ⊢
      by_cases ea : a=row
      · have eb : b≠z.natReg 8 := fun eq => hit (by rw [ea,eq])
        omega
      · omega

end OMA.TspRecovery

namespace W254

/-- The maximal cost of a row, including the exit test on its last column. -/
def rowCost (m : Nat) := 7+33*m

/-- The active-list round, from PC 39 back to PC 39. -/
def roundCost (m : Nat) := 32+m*rowCost m

/-- Costs for setup, the two-dimensional bound scan, at most n adaptive rounds, and output. -/
def programBound (n : Nat) :=
  (25+6*n+n*(5+6*n)) + n*roundCost n + (104+6*n)

theorem rowCost_mono {m n : Nat} (h : m ≤ n) : rowCost m ≤ rowCost n :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 33 h) 7

theorem roundCost_mono {m n : Nat} (h : m ≤ n) : roundCost m ≤ roundCost n :=
  Nat.add_le_add_left (Nat.mul_le_mul h (rowCost_mono h)) 32

theorem size_le_cap (n : Nat) : n ≤ (n+1)^7 := by
  have once : (n+1)^1 ≤ (n+1)^7 := Nat.pow_le_pow_right (by omega) (by decide)
  simpa only [Nat.pow_one] using Nat.le_trans (show n ≤ (n+1)^1 by simp) once

/-- A single exponent handles both the instruction fuel and all oracle input sizes. -/
theorem programBound_le_cap (n : Nat) (large : 3 ≤ n) : programBound n ≤ (n+1)^7 := by
  let a := n+1
  have pos : 0 < a := by simp [a]
  have one : 1 ≤ a^3 := Nat.one_le_pow _ _ pos
  have small : n ≤ a := by simp [a]
  have ni : n ≤ a^3 := Nat.le_trans small (by simpa using
      (Nat.pow_le_pow_right pos (show 1 ≤ 3 by decide)))
  have sq : n*n ≤ a^3 := Nat.le_trans (Nat.mul_le_mul small small) (by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using
      (Nat.pow_le_pow_right pos (show 2 ≤ 3 by decide)))
  have cu : (n*n)*n ≤ a^3 := by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using
      (Nat.mul_le_mul (Nat.mul_le_mul small small) small)
  have expanded : programBound n = 129+49*n+13*(n*n)+33*((n*n)*n) := by
    simp only [programBound,roundCost,rowCost,Nat.mul_add]
    rw [Nat.mul_comm n 5,Nat.mul_comm n 32,Nat.mul_comm n 7,
      Nat.mul_left_comm n 6 n,Nat.mul_left_comm n 7 n,Nat.mul_left_comm n 33 n,
      Nat.mul_left_comm n 33 (n*n),←Nat.mul_assoc n n n]
    omega
  have bound : programBound n ≤ 224*a^3 := by
    rw [expanded]
    omega
  have scale : 224 ≤ a^4 := Nat.le_trans (show 224 ≤ 4^4 by decide)
      (Nat.pow_le_pow_left (show 4 ≤ a by omega) 4)
  calc
    programBound n ≤ 224*a^3 := bound
    _ ≤ a^4*a^3 := Nat.mul_le_mul_right _ scale
    _ = a^7 := (Nat.pow_add a 4 3).symm

end W254

namespace OMA.TspRecovery
open OMA.S_mo_515627

structure RowInv (start : Registers) (w : Nat → Nat → ℝ) (s : Registers) : Prop where
  pc : s.pc=44
  frame : MatrixFrame start s
  count : s.natReg 7 ≤ start.natReg 6
  previous : ∀ a b, a < s.natReg 7 → b < start.natReg 6 → s.query (a,b)=matrixValue start w a b

theorem fill_rows (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (start s : Registers) (large : 32 ≤ start.natReg 4) (unit : start.natReg 2=1)
    (initial : RowInv start w s) :
    ∃ ticks t, W254.Exec (program tour) w o limit ticks s t ∧
      ticks ≤ (start.natReg 6-s.natReg 7)*(7+33*start.natReg 6) ∧
      RowInv start w t ∧ t.natReg 7=start.natReg 6 := by
  apply W254.Steps.bounded_loop (RowInv start w) (fun t => t.natReg 7=start.natReg 6)
    (fun t => start.natReg 6-t.natReg 7) (7+33*start.natReg 6) _ s initial
  intro z inv notDone
  have bound := inv.count
  have k := inv.frame.nat 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have one := inv.frame.nat 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have base := inv.frame.nat 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have first := matrix_row_begin tour w o limit z inv.pc (by omega) (by omega)
  let addr := z.natReg 4+z.natReg 7
  let u := {z with pc:=48, natReg:=Function.update
     (Function.update (Function.update z.natReg 9 addr) 10 (z.natReg addr)) 8 0}
  have frame : MatrixFrame z u := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro r r7 r8 r9 r10 r11
    simp [u,Function.update_of_ne r8,Function.update_of_ne r9,Function.update_of_ne r10]
  have col0 : u.natReg 8=0 := by simp [u]
  have value : u.natReg 10=start.natReg (start.natReg 4+z.natReg 7) := by
    have eq := inv.frame.high addr (by dsimp [addr]; omega)
    simpa [u,addr,base,Function.update] using eq
  have cinv : ColInv start w (z.natReg 7) u := by
    refine ⟨rfl, inv.frame.trans frame,?_,value,by rw [col0]; omega,?_⟩
    · simp [u,Function.update]
    · intro a b ha hb h
      change z.query (a,b)=_
      unfold GridBefore at h
      rw [col0] at h
      exact inv.previous a b (by omega) hb
  obtain ⟨j,v,middle,price,done,last⟩ := fill_columns tour w o limit start u (z.natReg 7) large unit cinv
  have vk := done.frame.nat 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have vv := done.frame.nat 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have row := done.rowIndex
  have close := matrix_cols_done tour w o limit v done.pc (by omega)
  have next := matrix_row_next tour w o limit {v with pc:=81} rfl
  let t := {v with pc:=44, natReg:=Function.update v.natReg 7 (v.natReg 7+v.natReg 2)}
  have t7 : t.natReg 7=z.natReg 7+1 := by simp [t,row,vv,unit]
  have frame' : MatrixFrame v t := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro r r7 _ _ _ _
    simp [t,Function.update_of_ne r7]
  refine ⟨4+j+1+2,t,((first.trans middle).trans close).trans next,?_,⟨rfl,done.frame.trans frame',?_,?_⟩,?_⟩
  · rw [col0,Nat.sub_zero,Nat.mul_comm] at price
    omega
  · omega
  · intro a b ha hb
    apply done.previous a b (by omega) hb
    unfold GridBefore
    omega
  · omega

theorem complete_matrix (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=44) (large : 32 ≤ s.natReg 4) (one : s.natReg 2=1)
    (zero : s.natReg 7=0) :
    ∃ k t, W254.Exec (program tour) w o limit k s t ∧ k ≤ s.natReg 6*(7+33*s.natReg 6)+1 ∧
      MatrixFrame s t ∧ t.pc=83 ∧
      ∀ i j, i < s.natReg 6 → j < s.natReg 6 → t.query (i,j)=matrixValue s w i j := by
  have initial : RowInv s w s := ⟨pc,MatrixFrame.refl s,by omega,fun a b h _ => by omega⟩
  obtain ⟨k,v,trace,cost,good,done⟩ := fill_rows tour w o limit s s large one initial
  have v6 := good.frame.nat 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have last := matrix_rows_done tour w o limit v good.pc (by omega)
  refine ⟨k+1,{v with pc:=83},trace.trans last,?_,good.frame,rfl,?_⟩
  · rw [zero,Nat.sub_zero] at cost
    omega
  · intro i j hi hj
    exact good.previous i j (by omega) hj

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

def logicalWeight (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) : Nat → Nat → ℝ :=
  if tour then shifted (effectiveWeight n w) (fun x => -effectiveWeight n w (n-1) x)
  else effectiveWeight n w

def commonMagnitude (n : Nat) (w : Nat → Nat → ℝ) : ℝ := 3 * inputMagnitude n w

theorem logical_symmetric (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) :
    logicalWeight tour n w i j=logicalWeight tour n w j i := by
  cases tour with
  | false => exact effectiveWeight_symm n w _ _
  | true => exact shiftedWeight_symm n w _ _ _

theorem logical_bounded (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) :
    |logicalWeight tour n w i j|≤ commonMagnitude n w := by
  cases tour with
  | true => exact shiftedWeight_abs_le n w _ _ _
  | false =>
    have h := effectiveWeight_abs_le n w i j
    have D := inputMagnitude_nonneg n w
    change |effectiveWeight n w i j|≤ 3*inputMagnitude n w
    linarith

/-- Logical meaning of the control registers and the two disjoint buffers.
Scratch registers and pre-existing query entries are unconstrained. -/
structure RoundRegs (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (first : Bool)
    (a b : Nat) (U out : List Nat) (s : Registers) : Prop where
  n0 : s.natReg 0=n
  n1 : s.natReg 1=0
  n2 : s.natReg 2=1
  n3 : s.natReg 3=n-1
  n4 : s.natReg 4=n+64
  n5 : s.natReg 5=n+64+n
  n6 : s.natReg 6=U.length
  n15 : s.natReg 15=b
  n16 : s.natReg 16=a
  n18 : s.natReg 18=out.length
  n19 : s.natReg 19=(if first then 1 else 0)
  n20 : s.natReg 20=(if tour then 1 else 0)
  r1 : s.realReg 1=1
  r3 : s.realReg 3=(U.length : ℝ)
  r4 : s.realReg 4=commonMagnitude n w+1
  r7 : s.realReg 7=6
  active : ∀ i, i < U.length → s.natReg (n+64+i)=labelAt U i
  output : ∀ i, i < out.length → s.natReg (n+64+n+i)=labelAt out i
  total : out.length+U.length=n

def AtRound (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (first : Bool)
    (a b : Nat) (U out : List Nat) (s : Registers) : Prop :=
  s.pc=39 ∧ RoundRegs tour n w first a b U out s

variable {tour first : Bool} {n a b : Nat} {w : Nat → Nat → ℝ}
  {U out : List Nat} {s t : Registers}

theorem RoundRegs.transfer
    (reg : RoundRegs tour n w first a b U out s)
    (nat : ∀ i : Nat, (i < 7 ∨ i=15 ∨ i=16 ∨ i=18 ∨ i=19 ∨ i=20 ∨ 32 ≤ i) →
       t.natReg i=s.natReg i)
    (real : ∀ i : Nat, (i=1 ∨ i=3 ∨ i=4 ∨ i=7) → t.realReg i=s.realReg i) :
    RoundRegs tour n w first a b U out t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,reg.total⟩
  · exact (nat 0 (by decide)).trans reg.n0
  · exact (nat 1 (by decide)).trans reg.n1
  · exact (nat 2 (by decide)).trans reg.n2
  · exact (nat 3 (by decide)).trans reg.n3
  · exact (nat 4 (by decide)).trans reg.n4
  · exact (nat 5 (by decide)).trans reg.n5
  · exact (nat 6 (by decide)).trans reg.n6
  · exact (nat 15 (by decide)).trans reg.n15
  · exact (nat 16 (by decide)).trans reg.n16
  · exact (nat 18 (by decide)).trans reg.n18
  · exact (nat 19 (by decide)).trans reg.n19
  · exact (nat 20 (by decide)).trans reg.n20
  · exact (real 1 (by decide)).trans reg.r1
  · exact (real 3 (by decide)).trans reg.r3
  · exact (real 4 (by decide)).trans reg.r4
  · exact (real 7 (by decide)).trans reg.r7
  · intro i hi
    exact (nat _ (by omega)).trans (reg.active i hi)
  · intro i hi
    exact (nat _ (by omega)).trans (reg.output i hi)

theorem RoundRegs.matrixTransfer
    (reg : RoundRegs tour n w first a b U out s) (frame : MatrixFrame s t) :
    RoundRegs tour n w first a b U out t :=
  reg.transfer (fun i hi => frame.nat i (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun i hi => frame.real i (by omega))

theorem RoundRegs.effective
    (reg : RoundRegs tour n w first a b U out s) (x y : Nat) :
    machineEffective s (inputWeight n w) x y=logicalWeight tour n w x y := by
  cases tour <;> simp [machineEffective,logicalWeight,reg.n20,reg.n1,reg.n3,
    effectiveWeight,shifted,sub_eq_add_neg]

def roundWeight (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (first : Bool)
    (a b m : Nat) : Nat → Nat → ℝ :=
  let h := logicalWeight tour n w
  if first then h else shifted h (pin h a b ((6*(m:ℝ)+1)*(commonMagnitude n w+1)))

theorem RoundRegs.matrixValue
    (reg : RoundRegs tour n w first a b U out s)
    (penalty : s.realReg 6=(6*(U.length:ℝ)+1)*(commonMagnitude n w+1))
    (i j : Nat) (hi : i < U.length) (hj : j < U.length) :
    OMA.TspRecovery.matrixValue s (inputWeight n w) i j =
      roundWeight tour n w first a b U.length (labelAt U i) (labelAt U j) := by
  simp only [OMA.TspRecovery.matrixValue,reg.n4,reg.active i hi,reg.active j hj,reg.n1,reg.n15,
    reg.n16,reg.n19,penalty,reg.effective,roundWeight]
  cases first <;> simp [shifted,pin] <;> split_ifs <;> ring

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

def firstActive (tour : Bool) (n : Nat) : List Nat := List.range (n-(if tour then 1 else 0))
def firstOutput (tour : Bool) (n : Nat) : List Nat := if tour then [n-1] else []

theorem initialize_round (tour : Bool) (n : Nat) (hn : 3 ≤ n) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) : ∃ k ≤ 25+6*n+n*(5+6*n), ∃ s a b,
    W254.Exec (program tour) (inputWeight n w) o limit k (initialRegisters n) s ∧
    AtRound tour n w true a b (firstActive tour n) (firstOutput tour n) s := by
  obtain ⟨i,h,header,cost,hreg⟩ := header_exec tour n (inputWeight n w) o limit
  let m := n-(if tour then 1 else 0)
  obtain ⟨u,init,uf⟩ := initialize_array tour (inputWeight n w) o limit h (n+64) m
    (by omega) hreg.address hreg.base hreg.active hreg.one hreg.unit hreg.index hreg.count
  have nu (r : Nat) (small : r < 32) (c7 : r≠7) (c9 : r≠9) : u.natReg r=h.natReg r :=
    uf.controls r (by omega) c7 c9
  have n0 := (nu 0 (by decide) (by decide) (by decide)).trans hreg.size
  have n2 := (nu 2 (by decide) (by decide) (by decide)).trans hreg.one
  have r1 := (uf.realControls 1 (by decide)).trans hreg.unit
  have r2 := (uf.realControls 2 (by decide)).trans hreg.multiplier
  have r5 := (uf.realControls 5 (by decide)).trans hreg.boundSeed
  obtain ⟨t,scan,frame,at39,D,W⟩ := bound_scan tour n w o limit {u with pc:=26} rfl n0 n2 r5 r2 r1
  have nc (r : Nat) (small : r < 32) (c7 : r≠7) (c8 : r≠8) (c9 : r≠9) : t.natReg r=h.natReg r :=
    (frame.natReg r c7 c8).trans (nu r small c7 c9)
  have rc (r : Nat) (c3 : r≠3) (c4 : r≠4) (c5 : r≠5) (c11 : r≠11) : t.realReg r=h.realReg r :=
    (frame.realReg r c4 c5 c11).trans (uf.realControls r c3)
  have mb : m ≤ n := Nat.sub_le .. 
  have hc : i ≤ 20 := by cases tour <;> simp_all
  refine ⟨i+(6*m+1)+(n*(5+6*n)+4),by omega,t,t.natReg 16,t.natReg 15,
    (header.trans init).trans scan,at39,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (nc 0 (by decide) (by decide) (by decide) (by decide)).trans hreg.size
  · exact (nc 1 (by decide) (by decide) (by decide) (by decide)).trans hreg.zero
  · exact (nc 2 (by decide) (by decide) (by decide) (by decide)).trans hreg.one
  · exact (nc 3 (by decide) (by decide) (by decide) (by decide)).trans hreg.pivot
  · exact (nc 4 (by decide) (by decide) (by decide) (by decide)).trans hreg.base
  · exact (nc 5 (by decide) (by decide) (by decide) (by decide)).trans hreg.output
  · simpa [firstActive] using (nc 6 (by decide) (by decide) (by decide) (by decide)).trans hreg.active
  · have e := (nc 18 (by decide) (by decide) (by decide) (by decide)).trans hreg.emitted
    cases tour <;> simpa [firstOutput] using e
  · exact (nc 19 (by decide) (by decide) (by decide) (by decide)).trans hreg.firstQuery
  · exact (nc 20 (by decide) (by decide) (by decide) (by decide)).trans hreg.mode
  · exact (rc 1 (by decide) (by decide) (by decide) (by decide)).trans hreg.unit
  · simpa [firstActive,m] using (frame.realReg 3 (by decide) (by decide) (by decide)).trans uf.realCount
  · exact W
  · exact (rc 7 (by decide) (by decide) (by decide) (by decide)).trans hreg.pinScale
  · intro j hj
    have jm : j < m := by simpa [firstActive,m] using hj
    have e := (frame.natReg (n+64+j) (by omega) (by omega)).trans (uf.labels j jm)
    simpa [labelAt,firstActive,List.getElem?_eq_getElem hj] using e
  · intro j hj
    cases tour with
    | false => simp [firstOutput] at hj
    | true =>
      have j0 : j=0 := by simpa [firstOutput] using hj
      subst j
      have e := (frame.natReg (n+64+n) (by omega) (by omega)).trans
        ((uf.output (n+64+n) (by omega)).trans (hreg.pivotOutput rfl))
      simpa [firstOutput,labelAt] using e
  · cases tour <;> simp [firstActive,firstOutput] <;> omega

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

def answerPair (o : EdgeOracle) (limit : Nat) (s : Registers) : Nat × Nat :=
  o (min limit (s.natReg 6)) (fun i j => s.query (i,j))

def answerLabel (s : Registers) (idx : Nat) : Nat := s.natReg (s.natReg 4+idx)

def selectedIndex (o : EdgeOracle) (limit : Nat) (s : Registers) : Nat :=
  let ans := answerPair o limit s
  if s.natReg 19 ≤ s.natReg 1 ∧ answerLabel s ans.1=s.natReg 15 then ans.2 else ans.1

def AskFinished (o : EdgeOracle) (limit : Nat) (s t : Registers) : Prop :=
  t.pc=99 ∧ t.natReg 14=selectedIndex o limit s ∧
  t.natReg 16=answerLabel s (selectedIndex o limit s) ∧
  t.natReg 15=(if s.natReg 19 ≤ s.natReg 1 then s.natReg 15 else answerLabel s (answerPair o limit s).2) ∧
  t.natReg 19=0 ∧ t.realReg=s.realReg ∧ t.query=s.query ∧
  (∀ r, r≠9 → r≠10 → r≠11 → r≠12 → r≠13 → r≠14 → r≠15 → r≠16 → r≠19 → t.natReg r=s.natReg r)

def DidAsk (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) : Prop :=
  ∃ k ≤ 13, ∃ t, W254.Exec (program tour) w o limit k s t ∧ AskFinished o limit s t

private theorem askBounds (pcs : List Nat) (h : pcs.all (fun i => decide (i < 217))=true) :
    ∀ i∈pcs, i < 217 := fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)


@[local simp] private theorem askEqFollowNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    follow tour w o limit [] s=s := rfl
@[local simp] private theorem askEqFollowCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    follow tour w o limit (p::ps) s=follow tour w o limit ps (advance (codeAt tour p) s w o limit) := rfl
@[local simp] private theorem askEqAlignNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    aligned tour w o limit [] s ↔ True := Iff.rfl
@[local simp] private theorem askEqAlignCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    aligned tour w o limit (p::ps) s ↔ s.pc=p ∧ aligned tour w o limit ps (advance (codeAt tour p) s w o limit) := Iff.rfl
@[local simp] private theorem askEqUpdate {A B : Type} [DecidableEq A] (f : A → B) (a : A) (v : B) (x : A) :
    Function.update f a v x=(if x=a then v else f x) := by
  by_cases e : x=a
  · subst x
    simp
  · simp [Function.update_of_ne e,e]
@[local simp] private theorem askEqAdvance (c : Instruction) (s : Registers) (w : Nat → Nat → ℝ)
    (oracle : EdgeOracle) (limit : Nat) : advance c s w oracle limit = (
  let step := {s with pc := s.pc + 1}
  let nput := fun out v => {step with natReg := Function.update s.natReg out v}
  let rput := fun (out : ℕ) (v : ℝ) => {step with realReg := Function.update s.realReg out v}
  let nr := s.natReg
  let rr := s.realReg
  match c with
  | .nset out v => nput out v
  | .nplus out a b => nput out (nr a + nr b)
  | .nminus out a b => nput out (nr a - nr b)
  | .nload out addr => nput out (nr (nr addr))
  | .nstore addr src => nput (nr addr) (nr src)
  | .rconst out v => rput out v
  | .rplus out a b => rput out (rr a + rr b)
  | .rminus out a b => rput out (rr a - rr b)
  | .rtimes out a b => rput out (rr a * rr b)
  | .rdiv out a b => rput out (rr a / rr b)
  | .rload out addr => rput out (rr (nr addr))
  | .rstore addr src => rput (nr addr) (rr src)
  | .readWeight out i j => rput out (undirected w (nr i) (nr j))
  | .queryEntry i j src => {step with query := Function.update s.query (nr i,nr j) (rr src)}
  | .ask size outA outB =>
    let ans := oracle (min limit (nr size)) (fun i j => s.query (i,j))
    {step with natReg := Function.update (Function.update nr outA ans.1) outB ans.2}
  | .branchN a b yes no => {s with pc := if nr a ≤ nr b then yes else no}
  | .branchR a b yes no => {s with pc := if rr a ≤ rr b then yes else no}
  ) := rfl

@[local simp] private theorem askEqPair (o : EdgeOracle) (limit : Nat) (s : Registers) :
    answerPair o limit s=o (min limit (s.natReg 6)) (fun i j => s.query (i,j)) := rfl
@[local simp] private theorem askEqLabel (s : Registers) (i : Nat) :
    answerLabel s i=s.natReg (s.natReg 4+i) := rfl
@[local simp] private theorem askEqSelected (o : EdgeOracle) (limit : Nat) (s : Registers) :
    selectedIndex o limit s = (if s.natReg 19 ≤ s.natReg 1 ∧ answerLabel s (answerPair o limit s).1=s.natReg 15
      then (answerPair o limit s).2 else (answerPair o limit s).1) := rfl


set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem ask_first (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0)
    (flag : ¬ s.natReg 19 ≤ s.natReg 1) : DidAsk tour w o limit s := by
  have addr_1_9 : s.natReg 4+(answerPair o limit s).1 ≠ 9 := by omega
  have addr_1_10 : s.natReg 4+(answerPair o limit s).1 ≠ 10 := by omega
  have addr_1_12 : s.natReg 4+(answerPair o limit s).1 ≠ 12 := by omega
  have addr_1_13 : s.natReg 4+(answerPair o limit s).1 ≠ 13 := by omega
  have addr_2_9 : s.natReg 4+(answerPair o limit s).2 ≠ 9 := by omega
  have addr_2_10 : s.natReg 4+(answerPair o limit s).2 ≠ 10 := by omega
  have addr_2_12 : s.natReg 4+(answerPair o limit s).2 ≠ 12 := by omega
  have addr_2_13 : s.natReg 4+(answerPair o limit s).2 ≠ 13 := by omega
  let pcs : List Nat := [83,84,85,86,87,88,89,90,91,97,98]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (askBounds pcs (by decide))
    simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro r h1 h2 h3 h4 h5 h6 h7 h8 h9; simp_all [pcs]) | (simp_all [pcs])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem ask_lt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0)
    (flag : s.natReg 19 ≤ s.natReg 1) (cmp : answerLabel s (answerPair o limit s).1 < s.natReg 15) : DidAsk tour w o limit s := by
  have zeroFlag : s.natReg 19=0 := by omega
  have addr_1_9 : s.natReg 4+(answerPair o limit s).1 ≠ 9 := by omega
  have addr_1_10 : s.natReg 4+(answerPair o limit s).1 ≠ 10 := by omega
  have addr_1_12 : s.natReg 4+(answerPair o limit s).1 ≠ 12 := by omega
  have addr_1_13 : s.natReg 4+(answerPair o limit s).1 ≠ 13 := by omega
  have addr_2_9 : s.natReg 4+(answerPair o limit s).2 ≠ 9 := by omega
  have addr_2_10 : s.natReg 4+(answerPair o limit s).2 ≠ 10 := by omega
  have addr_2_12 : s.natReg 4+(answerPair o limit s).2 ≠ 12 := by omega
  have addr_2_13 : s.natReg 4+(answerPair o limit s).2 ≠ 13 := by omega
  have : answerLabel s (answerPair o limit s).1 ≤ s.natReg 15 := by omega
  have : ¬ s.natReg 15 ≤ answerLabel s (answerPair o limit s).1 := by omega
  have : answerLabel s (answerPair o limit s).1 ≠ s.natReg 15 := by omega
  let pcs : List Nat := [83,84,85,86,87,88,92,93,97,98]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (askBounds pcs (by decide))
    simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro r h1 h2 h3 h4 h5 h6 h7 h8 h9; simp_all [pcs]) | (simp_all [pcs])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem ask_eq (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0)
    (flag : s.natReg 19 ≤ s.natReg 1) (cmp : answerLabel s (answerPair o limit s).1 = s.natReg 15) : DidAsk tour w o limit s := by
  have zeroFlag : s.natReg 19=0 := by omega
  have addr_1_9 : s.natReg 4+(answerPair o limit s).1 ≠ 9 := by omega
  have addr_1_10 : s.natReg 4+(answerPair o limit s).1 ≠ 10 := by omega
  have addr_1_12 : s.natReg 4+(answerPair o limit s).1 ≠ 12 := by omega
  have addr_1_13 : s.natReg 4+(answerPair o limit s).1 ≠ 13 := by omega
  have addr_2_9 : s.natReg 4+(answerPair o limit s).2 ≠ 9 := by omega
  have addr_2_10 : s.natReg 4+(answerPair o limit s).2 ≠ 10 := by omega
  have addr_2_12 : s.natReg 4+(answerPair o limit s).2 ≠ 12 := by omega
  have addr_2_13 : s.natReg 4+(answerPair o limit s).2 ≠ 13 := by omega
  have : answerLabel s (answerPair o limit s).1 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ answerLabel s (answerPair o limit s).1 := by omega
  let pcs : List Nat := [83,84,85,86,87,88,92,93,94,95,96]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (askBounds pcs (by decide))
    simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro r h1 h2 h3 h4 h5 h6 h7 h8 h9; simp_all [pcs]) | (simp_all [pcs])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem ask_gt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0)
    (flag : s.natReg 19 ≤ s.natReg 1) (cmp : answerLabel s (answerPair o limit s).1 > s.natReg 15) : DidAsk tour w o limit s := by
  have zeroFlag : s.natReg 19=0 := by omega
  have addr_1_9 : s.natReg 4+(answerPair o limit s).1 ≠ 9 := by omega
  have addr_1_10 : s.natReg 4+(answerPair o limit s).1 ≠ 10 := by omega
  have addr_1_12 : s.natReg 4+(answerPair o limit s).1 ≠ 12 := by omega
  have addr_1_13 : s.natReg 4+(answerPair o limit s).1 ≠ 13 := by omega
  have addr_2_9 : s.natReg 4+(answerPair o limit s).2 ≠ 9 := by omega
  have addr_2_10 : s.natReg 4+(answerPair o limit s).2 ≠ 10 := by omega
  have addr_2_12 : s.natReg 4+(answerPair o limit s).2 ≠ 12 := by omega
  have addr_2_13 : s.natReg 4+(answerPair o limit s).2 ≠ 13 := by omega
  have : ¬ answerLabel s (answerPair o limit s).1 ≤ s.natReg 15 := by omega
  have : s.natReg 15 ≤ answerLabel s (answerPair o limit s).1 := by omega
  have : answerLabel s (answerPair o limit s).1 ≠ s.natReg 15 := by omega
  let pcs : List Nat := [83,84,85,86,87,88,92,97,98]
  refine ⟨pcs.length,by decide,follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ _ _ (askBounds pcs (by decide))
    simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro r h1 h2 h3 h4 h5 h6 h7 h8 h9; simp_all [pcs]) | (simp_all [pcs])

theorem ask_select (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=83) (base : 32 ≤ s.natReg 4) (zero : s.natReg 1=0) :
    DidAsk tour w o limit s := by
  by_cases pin : s.natReg 19 ≤ s.natReg 1
  · rcases Nat.lt_trichotomy (answerLabel s (answerPair o limit s).1) (s.natReg 15) with h | h | h
    · exact ask_lt tour w o limit s pc base zero pin h
    · exact ask_eq tour w o limit s pc base zero pin h
    · exact ask_gt tour w o limit s pc base zero pin h
  · exact ask_first tour w o limit s pc base zero pin

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem prepare_query (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) (first : Bool) (a b : Nat) (U out : List Nat) (s : Registers)
    (state : AtRound tour n w first a b U out s) (hk : 2 ≤ U.length) :
    ∃ k ≤ U.length*W254.rowCost U.length+6, ∃ t,
      W254.Exec (program tour) (inputWeight n w) o limit k s t ∧
      t.pc=83 ∧ RoundRegs tour n w first a b U out t ∧
      MatrixFor U (fun i j => t.query (i,j)) (roundWeight tour n w first a b U.length) := by
  obtain ⟨pc,reg⟩ := state
  have more := outer_more tour (inputWeight n w) o limit s pc (by rw [reg.n6,reg.n2]; omega)
  let v := {s with pc:=40}
  have setup := matrix_start tour (inputWeight n w) o limit v rfl
  let z : Registers := {s with pc:=44, natReg:=Function.update s.natReg 7 0, realReg:=Function.update s.realReg 6 ((s.realReg 7*s.realReg 3+s.realReg 1)*s.realReg 4)}
  have nz (i : Nat) (ne : i≠7) : z.natReg i=s.natReg i := Function.update_of_ne ne ..
  have rz (i : Nat) (ne : i≠6) : z.realReg i=s.realReg i := Function.update_of_ne ne ..
  have zreg : RoundRegs tour n w first a b U out z :=
    reg.transfer (fun i hi => nz i (by omega)) (fun i hi => rz i (by omega))
  have penalty : z.realReg 6=(6*(U.length:ℝ)+1)*(commonMagnitude n w+1) := by
    simp [z,reg.r7,reg.r3,reg.r1,reg.r4]
  obtain ⟨j,t,fill,price,f,tdone,entries⟩ := complete_matrix tour (inputWeight n w) o limit z rfl
    (by rw [zreg.n4]; omega) zreg.n2 (by simp [z])
  refine ⟨1+4+j,?_,t,(more.trans setup).trans fill,tdone,zreg.matrixTransfer f,?_⟩
  · rw [zreg.n6] at price
    unfold W254.rowCost
    omega
  · intro i j hi hj
    rw [entries i j (by rw [zreg.n6]; exact hi) (by rw [zreg.n6]; exact hj)]
    exact zreg.matrixValue penalty i j hi hj

theorem choose_query (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (valid : validEndpoints o) (hp : endpointStep) (limit : Nat) (cap : n ≤ limit)
    (first : Bool) (a b : Nat) (U out : List Nat) (s : Registers)
    (reg : RoundRegs tour n w first a b U out s) (hu : U.Nodup) (hk : 2 ≤ U.length)
    (seed : first=false → TerminalSeed b U)
    (mat : MatrixFor U (fun i j => s.query (i,j)) (roundWeight tour n w first a b U.length)) :
    let i := selectedIndex o limit s
    let terminal := if first then answerLabel s (answerPair o limit s).2 else b
    i < U.length ∧ answerLabel s i=labelAt U i ∧ RoundChoice (logicalWeight tour n w) first a b U i terminal := by
  let q := fun i j => s.query (i,j)
  let ans := o U.length q
  have le : U.length ≤ limit := by have := reg.total; omega
  have actual : answerPair o limit s=ans := by simp [answerPair,ans,q,reg.n6,Nat.min_eq_right le]
  have label (i : Nat) (hi : i < U.length) : answerLabel s i=labelAt U i := by
    simpa [answerLabel,reg.n4] using reg.active i hi
  cases first with
  | true =>
    have e := first_query o valid U hu hk q (logicalWeight tour n w) (logical_symmetric tour n w) mat
    obtain ⟨hi,hj,suffix,best,last⟩ := e
    have sel : selectedIndex o limit s=ans.1 := by simp [selectedIndex,reg.n19,reg.n1,actual]
    simp only [sel,actual,Bool.true_eq,if_true,RoundChoice,label ans.2 hj]
    exact ⟨hi,label ans.1 hi,suffix,best,last⟩
  | false =>
    obtain ⟨v,hv,tv⟩ := seed rfl
    obtain ⟨r,hr,he⟩ := seed_from_previous hk hv tv
    obtain ⟨p1,p2,hu0,hr1,hr2,hr3⟩ := oracle_route o valid U hu hk q _
      (symmetric_shifted _ (logical_symmetric tour n w) _) mat
    have sel : selectedIndex o limit s =
        (if labelAt U ans.1=b then ans.2 else ans.1) := by
      simp [selectedIndex,actual,reg.n19,reg.n1,reg.n15,label _ p1]
    obtain ⟨hi,suffix,best⟩ := oracle_pinned o valid hp U hu hk (logicalWeight tour n w)
      (logical_symmetric tour n w) a b (commonMagnitude n w) (shiftedMagnitude_nonneg n w)
      (logical_bounded tour n w) r hr he q mat
    simp only [sel,Bool.false_eq_true,if_false,RoundChoice]
    exact ⟨hi,label _ hi,rfl,suffix,best⟩

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

def RemoveFinished (s t : Registers) : Prop :=
  let out := s.natReg 5 + s.natReg 18
  let slot := s.natReg 4 + s.natReg 14
  let last := s.natReg 4 + (s.natReg 6-1)
  t.pc=39 ∧ t.natReg 6=s.natReg 6-1 ∧ t.natReg 18=s.natReg 18+1 ∧
  t.realReg 3 = s.realReg 3 - s.realReg 1 ∧ t.query=s.query ∧
  (∀ r, r≠3 → t.realReg r=s.realReg r) ∧
  (∀ r, r < 32 → r≠6 → r≠9 → r≠17 → r≠18 → t.natReg r=s.natReg r) ∧
  (∀ r, 32 ≤ r → t.natReg r =
    if r=slot then s.natReg last else if r=out then s.natReg 16 else s.natReg r)


@[local simp] private theorem removeEqFollowNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    follow tour w o limit [] s=s := rfl
@[local simp] private theorem removeEqFollowCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    follow tour w o limit (p::ps) s=follow tour w o limit ps (advance (codeAt tour p) s w o limit) := rfl
@[local simp] private theorem removeEqAlignNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    aligned tour w o limit [] s ↔ True := Iff.rfl
@[local simp] private theorem removeEqAlignCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    aligned tour w o limit (p::ps) s ↔ s.pc=p ∧ aligned tour w o limit ps (advance (codeAt tour p) s w o limit) := Iff.rfl
@[local simp] private theorem removeEqUpdate {A B : Type} [DecidableEq A] (f : A → B) (a : A) (v : B) (x : A) :
    Function.update f a v x=(if x=a then v else f x) := by
  by_cases e : x=a
  · subst x
    simp
  · simp [Function.update_of_ne e,e]
@[local simp] private theorem removeEqAdvance (c : Instruction) (s : Registers) (w : Nat → Nat → ℝ)
    (oracle : EdgeOracle) (limit : Nat) : advance c s w oracle limit = (
  let step := {s with pc := s.pc + 1}
  let nput := fun out v => {step with natReg := Function.update s.natReg out v}
  let rput := fun (out : ℕ) (v : ℝ) => {step with realReg := Function.update s.realReg out v}
  let nr := s.natReg
  let rr := s.realReg
  match c with
  | .nset out v => nput out v
  | .nplus out a b => nput out (nr a + nr b)
  | .nminus out a b => nput out (nr a - nr b)
  | .nload out addr => nput out (nr (nr addr))
  | .nstore addr src => nput (nr addr) (nr src)
  | .rconst out v => rput out v
  | .rplus out a b => rput out (rr a + rr b)
  | .rminus out a b => rput out (rr a - rr b)
  | .rtimes out a b => rput out (rr a * rr b)
  | .rdiv out a b => rput out (rr a / rr b)
  | .rload out addr => rput out (rr (nr addr))
  | .rstore addr src => rput (nr addr) (rr src)
  | .readWeight out i j => rput out (undirected w (nr i) (nr j))
  | .queryEntry i j src => {step with query := Function.update s.query (nr i,nr j) (rr src)}
  | .ask size outA outB =>
    let ans := oracle (min limit (nr size)) (fun i j => s.query (i,j))
    {step with natReg := Function.update (Function.update nr outA ans.1) outB ans.2}
  | .branchN a b yes no => {s with pc := if nr a ≤ nr b then yes else no}
  | .branchR a b yes no => {s with pc := if rr a ≤ rr b then yes else no}
  ) := rfl


set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem remove_selected (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) (s : Registers) (pc : s.pc=99) (one : s.natReg 2=1)
    (active : 32 ≤ s.natReg 4) (output : 32 ≤ s.natReg 5)
    (separate : s.natReg 4+(s.natReg 6-1) ≠ s.natReg 5+s.natReg 18) :
    ∃ t, W254.Exec (program tour) w o limit 10 s t ∧ RemoveFinished s t := by
  have out_1 : s.natReg 5+s.natReg 18 ≠ 1 := by omega
  have reg1NEout : 1 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_2 : s.natReg 5+s.natReg 18 ≠ 2 := by omega
  have reg2NEout : 2 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_4 : s.natReg 5+s.natReg 18 ≠ 4 := by omega
  have reg4NEout : 4 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_5 : s.natReg 5+s.natReg 18 ≠ 5 := by omega
  have reg5NEout : 5 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_6 : s.natReg 5+s.natReg 18 ≠ 6 := by omega
  have reg6NEout : 6 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_9 : s.natReg 5+s.natReg 18 ≠ 9 := by omega
  have reg9NEout : 9 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_14 : s.natReg 5+s.natReg 18 ≠ 14 := by omega
  have reg14NEout : 14 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_16 : s.natReg 5+s.natReg 18 ≠ 16 := by omega
  have reg16NEout : 16 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_17 : s.natReg 5+s.natReg 18 ≠ 17 := by omega
  have reg17NEout : 17 ≠ s.natReg 5+s.natReg 18 := by omega
  have out_18 : s.natReg 5+s.natReg 18 ≠ 18 := by omega
  have reg18NEout : 18 ≠ s.natReg 5+s.natReg 18 := by omega
  have slot_1 : s.natReg 4+s.natReg 14 ≠ 1 := by omega
  have reg1NEslot : 1 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_2 : s.natReg 4+s.natReg 14 ≠ 2 := by omega
  have reg2NEslot : 2 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_4 : s.natReg 4+s.natReg 14 ≠ 4 := by omega
  have reg4NEslot : 4 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_5 : s.natReg 4+s.natReg 14 ≠ 5 := by omega
  have reg5NEslot : 5 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_6 : s.natReg 4+s.natReg 14 ≠ 6 := by omega
  have reg6NEslot : 6 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_9 : s.natReg 4+s.natReg 14 ≠ 9 := by omega
  have reg9NEslot : 9 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_14 : s.natReg 4+s.natReg 14 ≠ 14 := by omega
  have reg14NEslot : 14 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_16 : s.natReg 4+s.natReg 14 ≠ 16 := by omega
  have reg16NEslot : 16 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_17 : s.natReg 4+s.natReg 14 ≠ 17 := by omega
  have reg17NEslot : 17 ≠ s.natReg 4+s.natReg 14 := by omega
  have slot_18 : s.natReg 4+s.natReg 14 ≠ 18 := by omega
  have reg18NEslot : 18 ≠ s.natReg 4+s.natReg 14 := by omega
  have last_1 : s.natReg 4+(s.natReg 6-1) ≠ 1 := by omega
  have reg1NElast : 1 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_2 : s.natReg 4+(s.natReg 6-1) ≠ 2 := by omega
  have reg2NElast : 2 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_4 : s.natReg 4+(s.natReg 6-1) ≠ 4 := by omega
  have reg4NElast : 4 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_5 : s.natReg 4+(s.natReg 6-1) ≠ 5 := by omega
  have reg5NElast : 5 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_6 : s.natReg 4+(s.natReg 6-1) ≠ 6 := by omega
  have reg6NElast : 6 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_9 : s.natReg 4+(s.natReg 6-1) ≠ 9 := by omega
  have reg9NElast : 9 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_14 : s.natReg 4+(s.natReg 6-1) ≠ 14 := by omega
  have reg14NElast : 14 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_16 : s.natReg 4+(s.natReg 6-1) ≠ 16 := by omega
  have reg16NElast : 16 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_17 : s.natReg 4+(s.natReg 6-1) ≠ 17 := by omega
  have reg17NElast : 17 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  have last_18 : s.natReg 4+(s.natReg 6-1) ≠ 18 := by omega
  have reg18NElast : 18 ≠ s.natReg 4+(s.natReg 6-1) := by omega
  let pcs : List Nat := [99,100,101,102,103,104,105,106,107,108]
  refine ⟨follow tour w o limit pcs s,?_,?_⟩
  · apply follow_sound _ _ _ _ pcs _
    · intro i hi
      simp only [pcs,List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    · simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp_all [pcs]
    · simp_all [pcs]
    · simp_all [pcs]
    · simp_all [pcs]
    · simp_all [pcs]
    · intro r h
      simp_all [pcs]
    · intro r small r6 r9 r17 r18
      have h1 : r ≠ s.natReg 4 + s.natReg 14 := by omega
      have h2 : r ≠ s.natReg 5 + s.natReg 18 := by omega
      simp_all [pcs]
    · intro r large
      have h6 : r≠6 := by omega
      have h9 : r≠9 := by omega
      have h17 : r≠17 := by omega
      have h18 : r≠18 := by omega
      simp_all [pcs]

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

private theorem label_append_left (U : List Nat) (x j : Nat) (hj : j < U.length) :
    labelAt (U++[x]) j=labelAt U j := by
  unfold labelAt
  rw [List.getElem?_append_left hj]

private theorem label_append_last (U : List Nat) (x : Nat) :
    labelAt (U++[x]) U.length=x := by simp [labelAt,List.getElem?_append_right]

variable {tour first : Bool} {n a b : Nat} {w : Nat → Nat → ℝ}
  {U out : List Nat} {s t : Registers}

theorem regs_after_ask (o : EdgeOracle) (limit : Nat)
    (reg : RoundRegs tour n w first a b U out s) (post : AskFinished o limit s t)
    (label : answerLabel s (selectedIndex o limit s)=labelAt U (selectedIndex o limit s)) :
    RoundRegs tour n w false (labelAt U (selectedIndex o limit s))
      (if first then answerLabel s (answerPair o limit s).2 else b) U out t := by
  obtain ⟨_,idx,prev,term,flag,rr,_,keep⟩ := post
  have stable (r : Nat) (hr : r < 9 ∨ r=18 ∨ 19 < r) : t.natReg r=s.natReg r :=
    keep r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,reg.total⟩
  · exact (stable 0 (by decide)).trans reg.n0
  · exact (stable 1 (by decide)).trans reg.n1
  · exact (stable 2 (by decide)).trans reg.n2
  · exact (stable 3 (by decide)).trans reg.n3
  · exact (stable 4 (by decide)).trans reg.n4
  · exact (stable 5 (by decide)).trans reg.n5
  · exact (stable 6 (by decide)).trans reg.n6
  · cases first <;> simpa [reg.n19,reg.n1,reg.n15] using term
  · exact prev.trans label
  · exact (stable 18 (by decide)).trans reg.n18
  · exact flag
  · exact (stable 20 (by decide)).trans reg.n20
  · rw [rr]; exact reg.r1
  · rw [rr]; exact reg.r3
  · rw [rr]; exact reg.r4
  · rw [rr]; exact reg.r7
  · intro i hi
    exact (stable _ (by omega)).trans (reg.active i hi)
  · intro i hi
    exact (stable _ (by omega)).trans (reg.output i hi)

theorem regs_after_remove (i : Nat) (hi : i < U.length) (hk : 2 ≤ U.length)
    (reg : RoundRegs tour n w false a b U out s) (which : s.natReg 14=i)
    (post : RemoveFinished s t) : AtRound tour n w false a b (swapErase U i) (out++[a]) t := by
  obtain ⟨pc,dec,inc,rcount,_,rr,keep,heap⟩ := post
  have total := reg.total
  have stable (r : Nat) (small : r < 32) (hr : r≠6 ∧ r≠9 ∧ r≠17 ∧ r≠18) : t.natReg r=s.natReg r :=
    keep r small hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  have heap' (r : Nat) (large : 32 ≤ r) : t.natReg r =
    if r=n+64+i then labelAt U (U.length-1) else if r=n+64+n+out.length then a else s.natReg r := by
    simpa only [reg.n4,reg.n6,reg.n5,reg.n18,which,reg.n16,reg.active _ (show U.length-1 < U.length by omega)] using heap r large
  refine ⟨pc,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (stable 0 (by decide) (by decide)).trans reg.n0
  · exact (stable 1 (by decide) (by decide)).trans reg.n1
  · exact (stable 2 (by decide) (by decide)).trans reg.n2
  · exact (stable 3 (by decide) (by decide)).trans reg.n3
  · exact (stable 4 (by decide) (by decide)).trans reg.n4
  · exact (stable 5 (by decide) (by decide)).trans reg.n5
  · simpa [reg.n6] using dec
  · exact (stable 15 (by decide) (by decide)).trans reg.n15
  · exact (stable 16 (by decide) (by decide)).trans reg.n16
  · simpa [reg.n18] using inc
  · exact (stable 19 (by decide) (by decide)).trans reg.n19
  · exact (stable 20 (by decide) (by decide)).trans reg.n20
  · exact (rr 1 (by decide)).trans reg.r1
  · rw [rcount,reg.r3,reg.r1,swapErase_length,Nat.cast_sub (by omega : 1 ≤ U.length),Nat.cast_one]
  · exact (rr 4 (by decide)).trans reg.r4
  · exact (rr 7 (by decide)).trans reg.r7
  · intro j hj
    rw [swapErase_length] at hj
    change t.natReg (n+64+j)=(swapErase U i)[j]?.getD 0
    rw [heap' _ (by omega),swapErase_read U i j hj]
    have sep : n+64+j ≠ n+64+n+out.length := by omega
    by_cases eq : j=i
    · subst j
      simp
    · have neq : n+64+j ≠ n+64+i := by omega
      simp only [if_neg neq,if_neg sep,if_neg eq]
      exact reg.active j (by omega)
  · intro j hj
    have ub : j < out.length+1 := by simpa using hj
    rw [heap' _ (by omega)]
    have sep : n+64+n+j ≠ n+64+i := by omega
    rw [if_neg sep]
    by_cases eq : j=out.length
    · subst j
      rw [if_pos rfl,label_append_last]
    · have ne : n+64+n+j ≠ n+64+n+out.length := by omega
      rw [if_neg ne,label_append_left _ _ _ (by omega)]
      exact reg.output j (by omega)
  · simp only [List.length_append,List.length_singleton,swapErase_length]
    omega

theorem round_step (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (valid : validEndpoints o) (hp : endpointStep) (limit : Nat) (cap : n ≤ limit)
    (first : Bool) (a b : Nat) (U out : List Nat) (s : Registers)
    (state : AtRound tour n w first a b U out s) (hu : U.Nodup) (hk : 2 ≤ U.length)
    (seed : first=false → TerminalSeed b U) :
    ∃ k ≤ W254.roundCost n, ∃ t i terminal,
      W254.Exec (program tour) (inputWeight n w) o limit k s t ∧ i < U.length ∧
      RoundChoice (logicalWeight tour n w) first a b U i terminal ∧
      AtRound tour n w false (labelAt U i) terminal (swapErase U i) (out++[labelAt U i]) t := by
  obtain ⟨j,hj,u,make,pc,reg,mat⟩ := prepare_query tour n w o limit first a b U out s state hk
  obtain ⟨p,hp',v,ask,post⟩ := ask_select tour (inputWeight n w) o limit u pc (by rw [reg.n4]; omega) reg.n1
  obtain ⟨hi,sel,answer⟩ := choose_query tour n w o valid hp limit cap first a b U out u reg hu hk seed mat
  let i := selectedIndex o limit u
  let terminal := if first then answerLabel u (answerPair o limit u).2 else b
  have rv := regs_after_ask o limit reg post sel
  have sep : v.natReg 4+(v.natReg 6-1) ≠ v.natReg 5+v.natReg 18 := by
    rw [rv.n4,rv.n5,rv.n6,rv.n18]
    have := rv.total
    omega
  obtain ⟨t,erase,done⟩ := remove_selected tour (inputWeight n w) o limit v post.1 rv.n2
    (by rw [rv.n4]; omega) (by rw [rv.n5]; omega) sep
  refine ⟨j+p+10,?_,t,i,terminal,(make.trans ask).trans erase,hi,answer,?_⟩
  · apply Nat.le_trans _ (W254.roundCost_mono (show U.length ≤ n by have := reg.total; omega))
    unfold W254.roundCost
    omega
  · exact regs_after_remove i hi hk rv post.2.1 done

end OMA.TspRecovery

namespace OMA.TspRecovery.CopyLow
open OMA.S_mo_515627

inductive Atom where
  | input (i : Nat)
  | const (v : Nat)
  | address (offset : Nat)
  | cell (offset : Nat)
  deriving DecidableEq

abbrev Bank := Fin 32 → Atom

def val (original : Nat → Nat) (base : Nat) : Atom → Nat
  | .input i => original i
  | .const v => v
  | .address i => base+i
  | .cell i => original (base+i)

def plusAtom : Atom → Atom → Option Atom
  | .const x,.const y => some (.const (x+y))
  | .address x,.const y => some (.address (x+y))
  | .const x,.address y => some (.address (y+x))
  | _,_ => none

theorem plus_sound (original : Nat → Nat) (base : Nat) {x y z : Atom}
    (h : plusAtom x y = some z) :
    val original base x + val original base y = val original base z := by
  cases x <;> cases y <;> simp [plusAtom] at h <;>
    subst z <;> simp [val,Nat.add_comm,Nat.add_left_comm]

inductive Op where
  | set (dst : Fin 32) (value : Nat)
  | add (dst left right : Fin 32)
  | load (dst addr : Fin 32)

def Op.dst : Op → Fin 32
  | .set dst _ | .add dst _ _ | .load dst _ => dst

def Op.code : Op → Instruction
  | .set dst v => .nset dst v
  | .add dst a b => .nplus dst a b
  | .load dst a => .nload dst a

def Op.result (bank : Bank) : Op → Option Atom
  | .set _ v => some (.const v)
  | .add _ a b => plusAtom (bank a) (bank b)
  | .load _ a => match bank a with
    | .address off => some (.cell off)
    | _ => none

def replace (bank : Bank) (dst : Fin 32) (value : Atom) : Bank :=
  fun i => if i=dst then value else bank i

def compile (bank : Bank) : List Op → Option Bank
  | [] => some bank
  | op::ops => (op.result bank).bind (fun x => compile (replace bank op.dst x) ops)

def Models (s : Registers) (original : Nat → Nat) (base : Nat) (bank : Bank) : Prop :=
  (∀ i : Fin 32, s.natReg i = val original base (bank i)) ∧
  (∀ i, 32 ≤ i → s.natReg i = original i)

theorem model_update {s : Registers} {original : Nat → Nat} {base : Nat} {bank : Bank}
    (agree : Models s original base bank) (dst : Fin 32) (atom : Atom) (n : Nat)
    (ev : n = val original base atom) :
    Models {s with pc := s.pc+1, natReg := Function.update s.natReg dst.val n}
      original base (replace bank dst atom) := by
  constructor
  · intro i
    by_cases hit : i = dst
    · subst i
      simpa [replace] using ev
    · have diff : i.val ≠ dst.val := fun eq => hit (Fin.ext eq)
      simpa [replace,hit,Function.update_of_ne diff] using agree.1 i
  · intro i hi
    have diff : i ≠ dst.val := by have := dst.isLt; omega
    simpa [Function.update_of_ne diff] using agree.2 i hi

theorem advance_models (op : Op) {atom : Atom} {bank : Bank} {s : Registers}
    {original : Nat → Nat} {base : Nat} (large : 32 ≤ base)
    (agree : Models s original base bank) (result : op.result bank=some atom)
    (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) :
    Models (advance op.code s w o limit) original base (replace bank op.dst atom) := by
  cases op with
  | set dst v =>
    change some (Atom.const v) = some atom at result
    cases result
    exact model_update agree dst (.const v) v rfl
  | add dst i j =>
    apply model_update agree
    rw [agree.1 i,agree.1 j]
    exact plus_sound original base result
  | load dst i =>
    cases h : bank i <;> simp [Op.result,h] at result
    case address off =>
      subst atom
      apply model_update agree
      have addr := agree.1 i
      rw [h] at addr
      change s.natReg i = base+off at addr
      rw [addr]
      exact agree.2 _ (by omega)

theorem compile_sound {ops : List Op} {bank out : Bank}
    {prog : List Instruction} {start : Nat} {s : Registers}
    {original : Nat → Nat} {base : Nat} (large : 32 ≤ base)
    (fits : W254.FitsAt prog start (ops.map Op.code)) (pc : s.pc=start)
    (agree : Models s original base bank) (ok : compile bank ops = some out)
    (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) :
    ∃ t, W254.Exec prog w o limit ops.length s t ∧
      t.pc=start+ops.length ∧ Models t original base out := by
  induction ops generalizing bank start s with
  | nil =>
    change some bank = some out at ok
    cases ok
    exact ⟨s,.zero _,by simpa using pc,agree⟩
  | cons op ops ih =>
    let s' := advance op.code s w o limit
    cases r : op.result bank with
    | none => simp [compile,r] at ok
    | some v =>
      simp only [compile,r,Option.bind_some] at ok
      have align : s'.pc = start+1 := by cases op <;> change s.pc+1=start+1 <;> rw [pc]
      have tailFits : W254.FitsAt prog (start+1) (ops.map Op.code) :=
        W254.FitsAt.right (a:=[op.code]) (b:=ops.map Op.code) fits
      obtain ⟨t,trace,halt,model⟩ := ih tailFits align (advance_models op large agree r w o limit) ok
      have hit : prog[s.pc]? = some op.code := by
        rw [pc]
        exact fits.fetch (i:=0) rfl
      exact ⟨t,.more hit trace,by simp only [List.length_cons]; omega,model⟩

def initial : Bank := fun i =>
  if i=5 then .address 0 else if i=1 then .const 0 else .input i.val

def ops : List Op := [
  .add 31 5 1,
  .set 30 1,
  .set 0 0,
  .add 0 31 0,
  .set 1 1,
  .add 1 31 1,
  .set 2 2,
  .add 2 31 2,
  .set 3 3,
  .add 3 31 3,
  .set 4 4,
  .add 4 31 4,
  .set 5 5,
  .add 5 31 5,
  .set 6 6,
  .add 6 31 6,
  .set 7 7,
  .add 7 31 7,
  .set 8 8,
  .add 8 31 8,
  .set 9 9,
  .add 9 31 9,
  .set 10 10,
  .add 10 31 10,
  .set 11 11,
  .add 11 31 11,
  .set 12 12,
  .add 12 31 12,
  .set 13 13,
  .add 13 31 13,
  .set 14 14,
  .add 14 31 14,
  .set 15 15,
  .add 15 31 15,
  .set 16 16,
  .add 16 31 16,
  .set 17 17,
  .add 17 31 17,
  .set 18 18,
  .add 18 31 18,
  .set 19 19,
  .add 19 31 19,
  .set 20 20,
  .add 20 31 20,
  .set 21 21,
  .add 21 31 21,
  .set 22 22,
  .add 22 31 22,
  .set 23 23,
  .add 23 31 23,
  .set 24 24,
  .add 24 31 24,
  .set 25 25,
  .add 25 31 25,
  .set 26 26,
  .add 26 31 26,
  .set 27 27,
  .add 27 31 27,
  .set 28 28,
  .add 28 31 28,
  .set 29 29,
  .add 29 31 29,
  .add 31 29 30,
  .add 31 31 30,
  .add 30 29 30,
  .load 0 0,
  .load 1 1,
  .load 2 2,
  .load 3 3,
  .load 4 4,
  .load 5 5,
  .load 6 6,
  .load 7 7,
  .load 8 8,
  .load 9 9,
  .load 10 10,
  .load 11 11,
  .load 12 12,
  .load 13 13,
  .load 14 14,
  .load 15 15,
  .load 16 16,
  .load 17 17,
  .load 18 18,
  .load 19 19,
  .load 20 20,
  .load 21 21,
  .load 22 22,
  .load 23 23,
  .load 24 24,
  .load 25 25,
  .load 26 26,
  .load 27 27,
  .load 28 28,
  .load 29 29,
  .load 30 30,
  .load 31 31]

def finalBank : Bank := (compile initial ops).getD initial

theorem final_some : compile initial ops = some finalBank := by rfl

set_option maxRecDepth 10000 in
theorem final_cells : ∀ i : Fin 32, finalBank i = Atom.cell i.val := by decide +kernel

theorem copy_low (tour : Bool) (s : Registers) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (pc : s.pc=120) (zero : s.natReg 1=0) (large : 32 ≤ s.natReg 5) :
    ∃ t, W254.Exec (program tour) w o limit 97 s t ∧ t.pc=217 ∧
      (∀ i, i < 32 → t.natReg i = s.natReg (s.natReg 5+i)) ∧
      (∀ i, 32 ≤ i → t.natReg i = s.natReg i) := by
  have fits : W254.FitsAt (program tour) 120 (ops.map Op.code) :=
    ⟨(program tour).take 120,[],by cases tour <;> rfl,by cases tour <;> rfl⟩
  have init : Models s s.natReg (s.natReg 5) initial := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro i
    by_cases h : i=5
    · subst i
      simp [initial,val]
      rfl
    · by_cases h' : i=1
      · subst i
        simpa [initial,val] using zero
      · simp [initial,val,h,h']
  obtain ⟨t,trace,halt,model⟩ := compile_sound large fits pc init final_some w o limit
  refine ⟨t,trace,halt,?_,model.2⟩
  intro i hi
  simpa only [final_cells,val] using model.1 ⟨i,hi⟩

end OMA.TspRecovery.CopyLow

namespace OMA.TspRecovery
open OMA.S_mo_515627

private theorem highBounds (pcs : List Nat) (ok : pcs.all (fun i => decide (i < 217))=true) :
    ∀ i∈pcs, i < 217 := fun i hi => of_decide_eq_true (List.all_eq_true.mp ok i hi)


@[local simp] private theorem copyHighEqFollowNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    follow tour w o limit [] s=s := rfl
@[local simp] private theorem copyHighEqFollowCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    follow tour w o limit (p::ps) s=follow tour w o limit ps (advance (codeAt tour p) s w o limit) := rfl
@[local simp] private theorem copyHighEqAlignNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    aligned tour w o limit [] s ↔ True := Iff.rfl
@[local simp] private theorem copyHighEqAlignCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    aligned tour w o limit (p::ps) s ↔ s.pc=p ∧ aligned tour w o limit ps (advance (codeAt tour p) s w o limit) := Iff.rfl
@[local simp] private theorem copyHighEqUpdate {A B : Type} [DecidableEq A] (f : A → B) (a : A) (v : B) (x : A) :
    Function.update f a v x=(if x=a then v else f x) := by
  by_cases e : x=a
  · subst x
    simp
  · simp [Function.update_of_ne e,e]
@[local simp] private theorem copyHighEqAdvance (c : Instruction) (s : Registers) (w : Nat → Nat → ℝ)
    (oracle : EdgeOracle) (limit : Nat) : advance c s w oracle limit = (
  let step := {s with pc := s.pc + 1}
  let nput := fun out v => {step with natReg := Function.update s.natReg out v}
  let rput := fun (out : ℕ) (v : ℝ) => {step with realReg := Function.update s.realReg out v}
  let nr := s.natReg
  let rr := s.realReg
  match c with
  | .nset out v => nput out v
  | .nplus out a b => nput out (nr a + nr b)
  | .nminus out a b => nput out (nr a - nr b)
  | .nload out addr => nput out (nr (nr addr))
  | .nstore addr src => nput (nr addr) (nr src)
  | .rconst out v => rput out v
  | .rplus out a b => rput out (rr a + rr b)
  | .rminus out a b => rput out (rr a - rr b)
  | .rtimes out a b => rput out (rr a * rr b)
  | .rdiv out a b => rput out (rr a / rr b)
  | .rload out addr => rput out (rr (nr addr))
  | .rstore addr src => rput (nr addr) (rr src)
  | .readWeight out i j => rput out (undirected w (nr i) (nr j))
  | .queryEntry i j src => {step with query := Function.update s.query (nr i,nr j) (rr src)}
  | .ask size outA outB =>
    let ans := oracle (min limit (nr size)) (fun i j => s.query (i,j))
    {step with natReg := Function.update (Function.update nr outA ans.1) outB ans.2}
  | .branchN a b yes no => {s with pc := if nr a ≤ nr b then yes else no}
  | .branchR a b yes no => {s with pc := if rr a ≤ rr b then yes else no}
  ) := rfl


def HighSetup (s : Registers) : Prop :=
  s.natReg 1=0 ∧ s.natReg 2=1 ∧ s.natReg 21=32 ∧ 32 ≤ s.natReg 5 ∧ s.natReg 7 ≤ s.natReg 5

def HighPost (s t : Registers) : Prop :=
  t.pc=120 ∧ t.natReg 1=0 ∧ t.natReg 5=s.natReg 5 ∧
  ∀ r, 32 ≤ r → t.natReg r = if r < s.natReg 7 then s.natReg (s.natReg 5+r) else s.natReg r

def HighSingle (s t : Registers) : Prop :=
  t.pc=114 ∧ t.natReg 7=s.natReg 7-1 ∧ t.natReg 1=0 ∧ t.natReg 2=1 ∧
  t.natReg 21=32 ∧ t.natReg 5=s.natReg 5 ∧
  ∀ r, 32 ≤ r → t.natReg r =
    if r=s.natReg 7-1 then s.natReg (s.natReg 5+(s.natReg 7-1)) else s.natReg r

set_option maxRecDepth 8000 in
theorem copy_high_step (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=114) (setup : HighSetup s) (large : 32 < s.natReg 7) :
    ∃ t, W254.Exec (program tour) w o limit 6 s t ∧ HighSingle s t := by
  obtain ⟨zero,one,cut,base,separated⟩ := setup
  have guard : ¬ s.natReg 7 ≤ 32 := by omega
  have d1 : s.natReg 7-1 ≠ 1 := by omega
  have n1 : 1 ≠ s.natReg 7-1 := by omega
  have a1 : s.natReg 5+(s.natReg 7-1) ≠ 1 := by omega
  have d2 : s.natReg 7-1 ≠ 2 := by omega
  have n2 : 2 ≠ s.natReg 7-1 := by omega
  have a2 : s.natReg 5+(s.natReg 7-1) ≠ 2 := by omega
  have d5 : s.natReg 7-1 ≠ 5 := by omega
  have n5 : 5 ≠ s.natReg 7-1 := by omega
  have a5 : s.natReg 5+(s.natReg 7-1) ≠ 5 := by omega
  have d7 : s.natReg 7-1 ≠ 7 := by omega
  have n7 : 7 ≠ s.natReg 7-1 := by omega
  have a7 : s.natReg 5+(s.natReg 7-1) ≠ 7 := by omega
  have d9 : s.natReg 7-1 ≠ 9 := by omega
  have n9 : 9 ≠ s.natReg 7-1 := by omega
  have a9 : s.natReg 5+(s.natReg 7-1) ≠ 9 := by omega
  have d17 : s.natReg 7-1 ≠ 17 := by omega
  have n17 : 17 ≠ s.natReg 7-1 := by omega
  have a17 : s.natReg 5+(s.natReg 7-1) ≠ 17 := by omega
  have d21 : s.natReg 7-1 ≠ 21 := by omega
  have n21 : 21 ≠ s.natReg 7-1 := by omega
  have a21 : s.natReg 5+(s.natReg 7-1) ≠ 21 := by omega
  let pcs : List Nat := [114,115,116,117,118,119]
  refine ⟨follow tour w o limit pcs s,follow_sound _ _ _ _ pcs _ (highBounds pcs (by decide)) ?_,?_⟩
  · simp_all [pcs]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | (intro r hr
         have h7 : r≠7 := by omega
         have h9 : r≠9 := by omega
         have h17 : r≠17 := by omega
         simp_all [pcs])
      | (simp_all [pcs])

theorem copy_high_loop (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=114) (setup : HighSetup s) :
    ∃ k ≤ 6*s.natReg 7+1, ∃ t, W254.Exec (program tour) w o limit k s t ∧ HighPost s t := by
  by_cases small : s.natReg 7 ≤ 32
  · obtain ⟨zero,one,cut,base,separated⟩ := setup
    let t := advance (.branchN 7 21 120 115) s w o limit
    have hit : (program tour)[s.pc]?=some (.branchN 7 21 120 115) := by
      rw [pc]
      rfl
    refine ⟨1,by omega,t,W254.Steps.single hit,?_,zero,rfl,?_⟩
    · simp [t,advance,cut,small]
    · intro r hr
      have ge : ¬r < s.natReg 7 := by omega
      simp [t,advance,ge]
  · have large : 32 < s.natReg 7 := by omega
    obtain ⟨u,first,upc,dec,zero,one,cut,B,copy⟩ := copy_high_step tour w o limit s pc setup large
    have usetup : HighSetup u :=
      ⟨zero,one,cut,by rw [B]; exact setup.2.2.2.1,by rw [dec,B]; exact Nat.le_trans (Nat.sub_le ..) setup.2.2.2.2⟩
    obtain ⟨k,kbound,t,rest,hpc,zeroT,baseT,post⟩ := copy_high_loop tour w o limit u upc usetup
    refine ⟨6+k,by omega,t,first.trans rest,hpc,zeroT,baseT.trans B,?_⟩
    intro r hr
    rw [post r hr,dec,B]
    by_cases before : r < s.natReg 7-1
    · have smaller : r < s.natReg 7 := by omega
      have addr := copy (s.natReg 5+r) (by omega)
      have distinct : s.natReg 5+r ≠ s.natReg 7-1 := by have := setup.2.2.2.2; omega
      simp only [if_pos before,if_pos smaller,if_neg distinct] at addr ⊢
      exact addr
    · rw [if_neg before,copy r hr]
      by_cases last : r=s.natReg 7-1
      · subst r
        have lt : s.natReg 7-1 < s.natReg 7 := by omega
        simp [lt]
      · have ge : ¬ r < s.natReg 7 := by omega
        simp [last,ge]
termination_by s.natReg 7
decreasing_by omega

theorem copy_to_halt (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=114) (setup : HighSetup s) :
    ∃ k ≤ 6*s.natReg 7+98, ∃ t, W254.Exec (program tour) w o limit k s t ∧ t.pc=217 ∧
      ∀ i, i < s.natReg 7 → t.natReg i=s.natReg (s.natReg 5+i) := by
  obtain ⟨k,hk,u,first,upc,zero,B,stable⟩ := copy_high_loop tour w o limit s pc setup
  obtain ⟨t,second,halt,low,high⟩ := CopyLow.copy_low tour u w o limit upc zero (by rw [B]; exact setup.2.2.2.1)
  refine ⟨k+97,by omega,t,first.trans second,halt,?_⟩
  intro i hi
  by_cases lt : i < 32
  · rw [low i lt,B]
    have beyond : ¬ s.natReg 5+i < s.natReg 7 := by have := setup.2.2.2.2; omega
    simpa [beyond] using stable (s.natReg 5+i) (by have := setup.2.2.2.1; omega)
  · have ge : 32 ≤ i := by omega
    simpa [high i ge,hi] using stable i ge

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627


@[local simp] private theorem emitLastEqFollowNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    follow tour w o limit [] s=s := rfl
@[local simp] private theorem emitLastEqFollowCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    follow tour w o limit (p::ps) s=follow tour w o limit ps (advance (codeAt tour p) s w o limit) := rfl
@[local simp] private theorem emitLastEqAlignNil (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) (s : Registers) :
    aligned tour w o limit [] s ↔ True := Iff.rfl
@[local simp] private theorem emitLastEqAlignCons (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit p : Nat) (ps : List Nat) (s : Registers) :
    aligned tour w o limit (p::ps) s ↔ s.pc=p ∧ aligned tour w o limit ps (advance (codeAt tour p) s w o limit) := Iff.rfl
@[local simp] private theorem emitLastEqUpdate {A B : Type} [DecidableEq A] (f : A → B) (a : A) (v : B) (x : A) :
    Function.update f a v x=(if x=a then v else f x) := by
  by_cases e : x=a
  · subst x
    simp
  · simp [Function.update_of_ne e,e]
@[local simp] private theorem emitLastEqAdvance (c : Instruction) (s : Registers) (w : Nat → Nat → ℝ)
    (oracle : EdgeOracle) (limit : Nat) : advance c s w oracle limit = (
  let step := {s with pc := s.pc + 1}
  let nput := fun out v => {step with natReg := Function.update s.natReg out v}
  let rput := fun (out : ℕ) (v : ℝ) => {step with realReg := Function.update s.realReg out v}
  let nr := s.natReg
  let rr := s.realReg
  match c with
  | .nset out v => nput out v
  | .nplus out a b => nput out (nr a + nr b)
  | .nminus out a b => nput out (nr a - nr b)
  | .nload out addr => nput out (nr (nr addr))
  | .nstore addr src => nput (nr addr) (nr src)
  | .rconst out v => rput out v
  | .rplus out a b => rput out (rr a + rr b)
  | .rminus out a b => rput out (rr a - rr b)
  | .rtimes out a b => rput out (rr a * rr b)
  | .rdiv out a b => rput out (rr a / rr b)
  | .rload out addr => rput out (rr (nr addr))
  | .rstore addr src => rput (nr addr) (rr src)
  | .readWeight out i j => rput out (undirected w (nr i) (nr j))
  | .queryEntry i j src => {step with query := Function.update s.query (nr i,nr j) (rr src)}
  | .ask size outA outB =>
    let ans := oracle (min limit (nr size)) (fun i j => s.query (i,j))
    {step with natReg := Function.update (Function.update nr outA ans.1) outB ans.2}
  | .branchN a b yes no => {s with pc := if nr a ≤ nr b then yes else no}
  | .branchR a b yes no => {s with pc := if rr a ≤ rr b then yes else no}
  ) := rfl


def EmitLastPost (s t : Registers) : Prop :=
  let addr := s.natReg 5+s.natReg 18
  t.pc=114 ∧ t.natReg 7=s.natReg 0 ∧ t.natReg 5=s.natReg 5 ∧ HighSetup t ∧
  ∀ r, 32 ≤ r → t.natReg r = if r=addr then s.natReg (s.natReg 4) else s.natReg r

theorem emit_last (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=109) (zero : s.natReg 1=0) (one : s.natReg 2=1)
    (B : 32 ≤ s.natReg 5) (nB : s.natReg 0 ≤ s.natReg 5) :
    ∃ t, W254.Exec (program tour) w o limit 5 s t ∧ EmitLastPost s t := by
  have reg0 : 0 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg1 : 1 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg2 : 2 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg4 : 4 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg5 : 5 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg7 : 7 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg9 : 9 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg17 : 17 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg18 : 18 ≠ s.natReg 5+s.natReg 18 := by omega
  have reg21 : 21 ≠ s.natReg 5+s.natReg 18 := by omega
  let pcs : List Nat := [109,110,111,112,113]
  have within : ∀ i∈pcs, i < 217 := by
    intro i hi
    simp only [pcs,List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  refine ⟨follow tour w o limit pcs s,follow_sound _ _ _ _ pcs _ within ?_,?_⟩
  · simp_all [pcs]
  · refine ⟨?_,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
    all_goals first
      | (intro r large
         have d7 : r≠7 := by omega
         have d9 : r≠9 := by omega
         have d17 : r≠17 := by omega
         have d21 : r≠21 := by omega
         simp_all [pcs])
      | (simp_all [pcs])

theorem final_output (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (s : Registers) (pc : s.pc=109) (zero : s.natReg 1=0) (one : s.natReg 2=1)
    (B : 32 ≤ s.natReg 5) (nB : s.natReg 0 ≤ s.natReg 5) :
    ∃ k ≤ 6*s.natReg 0+103, ∃ t, W254.Exec (program tour) w o limit k s t ∧ t.pc=217 ∧
      ∀ i, i < s.natReg 0 → t.natReg i =
        if i=s.natReg 18 then s.natReg (s.natReg 4) else s.natReg (s.natReg 5+i) := by
  obtain ⟨u,first,upc,num,base,setup,copy⟩ := emit_last tour w o limit s pc zero one B nB
  obtain ⟨k,hk,t,last,halt,out⟩ := copy_to_halt tour w o limit u upc setup
  refine ⟨5+k,by omega,t,first.trans last,halt,?_⟩
  intro i hi
  rw [out i (by omega),base,copy _ (by omega)]
  by_cases eq : i=s.natReg 18
  · subst i
    simp
  · simp [eq]

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem round_final (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) (first : Bool) (a b : Nat) (U out : List Nat) (s : Registers)
    (state : AtRound tour n w first a b U out s) (hk : U.length=1) :
    ∃ k ≤ 104+6*n, ∃ t, W254.Exec (program tour) (inputWeight n w) o limit k s t ∧
      t.pc=217 ∧ (List.range n).map t.natReg=out++U := by
  obtain ⟨pc,reg⟩ := state
  have go := outer_final tour (inputWeight n w) o limit s pc (by rw [reg.n6,hk,reg.n2])
  let u : Registers := {s with pc:=109}
  obtain ⟨j,hj,t,last,halt,reads⟩ := final_output tour (inputWeight n w) o limit u rfl reg.n1 reg.n2
    (by change 32 ≤ s.natReg 5; rw [reg.n5]; omega)
    (by change s.natReg 0 ≤ s.natReg 5; rw [reg.n0,reg.n5]; omega)
  change j ≤ 6*s.natReg 0+103 at hj
  rw [reg.n0] at hj
  refine ⟨1+j,by omega,t,go.trans last,halt,?_⟩
  have total := reg.total
  cases U with
  | nil => simp at hk
  | cons x xs =>
    cases xs with
    | cons y ys => simp at hk
    | nil =>
      apply List.ext_getElem (by simp [total])
      intro i hi ht
      simp only [List.getElem_map,List.getElem_range]
      have hil : i < n := by simpa using hi
      have h := reads i (by change i < s.natReg 0; rwa [reg.n0])
      change t.natReg i=(if i=s.natReg 18 then s.natReg (s.natReg 4) else s.natReg (s.natReg 5+i)) at h
      rw [reg.n18,reg.n4,reg.n5] at h
      by_cases eq : i=out.length
      · subst i
        rw [h,if_pos rfl]
        have head := reg.active 0 (by decide)
        simpa [labelAt,List.getElem_append_right] using head
      · have before : i < out.length := by simp only [List.length_singleton] at total; omega
        rw [h,if_neg eq,List.getElem_append_left before]
        simpa [labelAt,List.getElem?_eq_getElem before] using reg.output i before

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

abbrev RoundPredicate := Bool → Nat → Nat → List Nat → List Nat → Registers → Prop

def RoundStep (states : RoundPredicate) (prog : List Instruction)
    (input h : Nat → Nat → ℝ) (o : EdgeOracle) (limit n : Nat) : Prop :=
  ∀ first a b U out s, states first a b U out s → U.Nodup → 2 ≤ U.length →
    (first=false → TerminalSeed b U) →
    ∃ k ≤ W254.roundCost n, ∃ t i terminal,
      W254.Exec prog input o limit k s t ∧ i < U.length ∧ RoundChoice h first a b U i terminal ∧
      states false (labelAt U i) terminal (swapErase U i) (out++[labelAt U i]) t

def RoundFinish (states : RoundPredicate) (prog : List Instruction)
    (input : Nat → Nat → ℝ) (o : EdgeOracle) (limit n : Nat) : Prop :=
  ∀ first a b U out s, states first a b U out s → U.length=1 →
    ∃ k ≤ 104+6*n, ∃ t, W254.Exec prog input o limit k s t ∧ t.pc=217 ∧
      (List.range n).map t.natReg=out++U

variable {states : RoundPredicate} {prog : List Instruction} {input h : Nat → Nat → ℝ}
  {o : EdgeOracle} {limit n : Nat}

private theorem uncons_seed {U suffix : List Nat} {x b i : Nat} (hi : i < U.length)
    (labels : (x::suffix).Perm U) (hx : x=labelAt U i) (last : (x::suffix).getLast?=some b)
    (size : 2 ≤ U.length) : TerminalSeed b (swapErase U i) := by
  subst x
  refine ⟨suffix,swapErase_perm_tail hi labels,?_⟩
  cases suffix with
  | nil =>
    have len := labels.length_eq
    simp only [List.length_cons,List.length_nil] at len
    omega
  | cons y tail => exact last

/-- Starting from a known terminal, compose all physical rounds and keep the actual list they emit. -/
theorem pinned_rounds (advanceRound : RoundStep states prog input h o limit n)
    (finish : RoundFinish states prog input o limit n) :
    ∀ (m : Nat) (U : List Nat) (a b : Nat) (out : List Nat) (s : Registers),
      U.length=m → 0 < m → U.Nodup → TerminalSeed b U → states false a b U out s →
      ∃ k t suffix, W254.Exec prog input o limit k s t ∧
        k ≤ (m-1)*W254.roundCost n+(104+6*n) ∧ t.pc=217 ∧
        (List.range n).map t.natReg=out++suffix ∧ TailTrace h b a U suffix := by
  intro m
  induction m with
  | zero => intro U a b out s len pos; omega
  | succ m ih =>
    intro U a b out s len pos nodup seed initial
    by_cases empty : m=0
    · subst m
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
      obtain ⟨suffix,perm,last⟩ := seed
      have equal := singleton_terminal perm last
      subst x
      obtain ⟨k,kb,t,trace,halt,output⟩ := finish false a b [b] out s initial rfl
      exact ⟨k,t,[b],trace,by simpa using kb,halt,output,.single a⟩
    · have size : 2 ≤ U.length := by omega
      obtain ⟨k,kb,t,i,terminal,first,hi,choice,mid⟩ :=
        advanceRound false a b U out s initial nodup size (fun _ => seed)
      change terminal=b ∧ ∃ suffix, PinnedOptimal h a b U (labelAt U i::suffix) at choice
      obtain ⟨eq,suffix,best⟩ := choice
      subst terminal
      have live := swapErase_nodup hi nodup
      have nextSeed := uncons_seed hi best.1 rfl best.2.1 size
      have smaller : (swapErase U i).length=m := by rw [swapErase_length,len]; omega
      obtain ⟨j,z,tail,last,jb,halt,eql,history⟩ :=
        ih (swapErase U i) (labelAt U i) b (out++[labelAt U i]) t smaller (by omega) live nextSeed mid
      have arith : m*W254.roundCost n=(m-1)*W254.roundCost n+W254.roundCost n := by
        conv => lhs; rw [show m=(m-1)+1 by omega,Nat.succ_mul]
      refine ⟨k+j,z,labelAt U i::tail,first.trans last,?_,halt,?_,.take i hi size ⟨suffix,best⟩ history⟩
      · simp only [Nat.add_sub_cancel] 
        omega
      · simpa only [List.append_assoc,List.singleton_append] using eql

/-- The first answer may choose both endpoints. All later tie choices are independent. -/
theorem first_rounds (advanceRound : RoundStep states prog input h o limit n)
    (finish : RoundFinish states prog input o limit n)
    {U out : List Nat} {a b : Nat} {s : Registers} (size : 2 ≤ U.length) (nodup : U.Nodup)
    (initial : states true a b U out s) :
    ∃ k t suffix, W254.Exec prog input o limit k s t ∧
      k ≤ (U.length-1)*W254.roundCost n+(104+6*n) ∧ t.pc=217 ∧
      (List.range n).map t.natReg=out++suffix ∧ PathOptimal h U suffix := by
  obtain ⟨k,kb,t,i,b',first,hi,choice,mid⟩ :=
    advanceRound true a b U out s initial nodup size (by intro h; cases h)
  change ∃ suffix, PathOptimal h U (labelAt U i::suffix) ∧ suffix.getLast?=some b' at choice
  obtain ⟨suffix,best,terminal⟩ := choice
  have seed : TerminalSeed b' (swapErase U i) := ⟨suffix,swapErase_perm_tail hi best.1,terminal⟩
  obtain ⟨j,z,tail,last,jb,halt,eql,history⟩ :=
    pinned_rounds advanceRound finish (U.length-1) (swapErase U i) (labelAt U i) b'
      (out++[labelAt U i]) t (swapErase_length _ _) (by omega) (swapErase_nodup hi nodup) seed mid
  have arith : (U.length-1)*W254.roundCost n=((U.length-1)-1)*W254.roundCost n+W254.roundCost n := by
    conv => lhs; rw [show U.length-1=((U.length-1)-1)+1 by omega,Nat.succ_mul]
  refine ⟨k+j,z,labelAt U i::tail,first.trans last,by omega,halt,?_,
    recover_first hi best terminal history⟩
  simpa only [List.append_assoc,List.singleton_append] using eql

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem walkCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j)
    (start finish : Nat) (mid : List Nat) (hs : start < k) (hf : finish < k)
    (hm : ∀ x ∈ mid, x < k) : walkCost w start mid finish = walkCost w' start mid finish := by
  induction mid generalizing start with
  | nil => exact agree start finish hs hf
  | cons x xs ih =>
    have hx : x < k := hm x (by simp)
    change w start x + walkCost w x xs finish = w' start x + walkCost w' x xs finish
    rw [agree start x hs hx, ih x hx (fun y hy => hm y (List.mem_cons_of_mem _ hy))]

theorem tourCost_congr_range {k : Nat} (w w' : Nat → Nat → ℝ) {t : List Nat}
    (order : t.Perm (List.range k)) (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    tourCost w t = tourCost w' t := by
  cases t with
  | nil => rfl
  | cons x xs =>
    have bounds : ∀ y ∈ x::xs, y < k := fun y hy => List.mem_range.mp (order.mem_iff.mp hy)
    have hx := bounds x (by simp)
    exact walkCost_congr_range w w' agree x x xs hx hx
      (fun y hy => bounds y (List.mem_cons_of_mem _ hy))

theorem admissibleTour_congr {k : Nat} (w w' : Nat → Nat → ℝ) (t : List Nat)
    (agree : ∀ i j, i < k → j < k → w i j = w' i j) :
    admissibleTour k w t ↔ admissibleTour k w' t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [← tourCost_congr_range w w' h.1 agree, ← tourCost_congr_range w w' hs agree]
    exact h.2 s hs
  · intro h
    refine ⟨h.1,?_⟩
    intro s hs
    rw [tourCost_congr_range w w' h.1 agree, tourCost_congr_range w w' hs agree]
    exact h.2 s hs

theorem effectiveWeight_agree (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) (hi : i < n) (hj : j < n) :
    effectiveWeight n w i j = undirected w i j :=
  undirected_agree_on_range (inputWeight n w) w
    (fun _ _ ha hb => if_pos ⟨ha,hb⟩) i j hi hj

theorem effectivePath_iff (n : Nat) (w : Nat → Nat → ℝ) (t : List Nat) :
    admissiblePath n (effectiveWeight n w) t ↔ admissiblePath n (undirected w) t :=
  admissiblePath_congr _ _ t (effectiveWeight_agree n w)

theorem effectiveTour_iff (n : Nat) (w : Nat → Nat → ℝ) (t : List Nat) :
    admissibleTour n (effectiveWeight n w) t ↔ admissibleTour n (undirected w) t :=
  admissibleTour_congr _ _ t (effectiveWeight_agree n w)

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

def goalFor (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (xs : List Nat) : Prop :=
  if tour then admissibleTour n w xs else admissiblePath n w xs

def outputOrder (n : Nat) (s : Registers) : List Nat := (List.range n).map s.natReg

/-- The physical machine obligation uses the clipped input supplied by the statement and the
exact output order at the first halt address. The same cap restricts every oracle call. -/
def FinishedTrace (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle) : Prop :=
  ∃ (ticks : Nat) (done : Registers),
    W254.Exec (program tour) (inputWeight n w) o ((n+1)^7) ticks (initialRegisters n) done ∧
    ticks ≤ W254.programBound n ∧ done.pc=217 ∧
    goalFor tour n (effectiveWeight n w) (outputOrder n done)

def AllFinished (tour : Bool) : Prop :=
  ∀ o, validEndpoints o → ∀ n, 3 ≤ n → ∀ w, FinishedTrace tour n w o

theorem goalFor_public (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (xs : List Nat) :
    goalFor tour n (effectiveWeight n w) xs ↔ goalFor tour n (undirected w) xs := by
  cases tour with
  | false => exact effectivePath_iff n w xs
  | true => exact effectiveTour_iff n w xs

theorem recovery_of_finished (tour : Bool) (allDone : AllFinished tour) :
    recovery validEndpoints (goalFor tour) := by
  refine ⟨program tour,7,?_⟩
  intro o valid n hn w
  obtain ⟨ticks,done,trace,budget,pc,result⟩ := allDone o valid n hn w
  have beyond : (program tour).length ≤ done.pc := by rw [program_length,pc] <;> decide
  have raw := W254.exec_run_at_end trace (Nat.le_trans budget (W254.programBound_le_cap n hn)) beyond
  change (program tour)[(run (program tour) (inputWeight n w) o ((n+1)^7) ((n+1)^7)
    (initialRegisters n)).pc]?=none ∧ goalFor tour n (undirected w) (outputOrder n
      (run (program tour) (inputWeight n w) o ((n+1)^7) ((n+1)^7) (initialRegisters n)))
  rw [raw]
  exact ⟨List.getElem?_eq_none beyond,(goalFor_public tour n w _).mp result⟩

theorem recovery_from_traces (paths : endpointStep → AllFinished false)
    (cycles : endpointStep → cycleFromPath → AllFinished true) :
    endpointStep → recovery validEndpoints admissiblePath ∧
      (cycleFromPath → recovery validEndpoints admissibleTour) :=
  fun hp => ⟨recovery_of_finished false (paths hp),
    fun hc => recovery_of_finished true (cycles hp hc)⟩

end OMA.TspRecovery

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem all_finished (tour : Bool) (hp : endpointStep) (cycle : tour=true → cycleFromPath) :
    AllFinished tour := by
  intro o valid n hn w
  let limit := (n+1)^7
  obtain ⟨j,price,s,a,b,setup,initial⟩ := initialize_round tour n hn w o limit
  have cap : n ≤ limit := W254.size_le_cap n
  have size : 2 ≤ (firstActive tour n).length := by
    cases tour <;> simp [firstActive] <;> omega
  have nodup : (firstActive tour n).Nodup := List.nodup_range
  have step : RoundStep (AtRound tour n w) (program tour) (inputWeight n w)
      (logicalWeight tour n w) o limit n := round_step tour n w o valid hp limit cap
  have finish : RoundFinish (AtRound tour n w) (program tour) (inputWeight n w) o limit n :=
    round_final tour n w o limit
  obtain ⟨k,t,tail,run,budget,halt,output,opt⟩ := first_rounds step finish size nodup initial
  refine ⟨j+k,t,setup.trans run,?_,halt,?_⟩
  · have m : (firstActive tour n).length-1 ≤ n := by simp [firstActive]; omega
    have mul := Nat.mul_le_mul_right (W254.roundCost n) m
    unfold W254.programBound
    omega
  · unfold outputOrder
    rw [output]
    cases tour with
    | false =>
      change admissiblePath n (effectiveWeight n w) tail
      simpa [firstActive,logicalWeight,admissiblePath,PathOptimal] using opt
    | true =>
      change admissibleTour n (effectiveWeight n w) ((n-1)::tail)
      exact cycle_of_optimal_shift (cycle rfl) n hn (effectiveWeight n w) (effectiveWeight_symm n w)
        tail opt.1 opt.2

end OMA.TspRecovery

/-- Polynomial endpoint and tour recovery in the specified real register machine.
The endpoint-pinning algorithm and path-to-tour shift are due to @RGerhardt-Pressmind. -/
theorem OMA.solution : OMA.R_mo_515627_R1.H3 :=
  OMA.TspRecovery.recovery_from_traces
    (fun hp => OMA.TspRecovery.all_finished false hp (by intro h; cases h))
    (fun hp hc => OMA.TspRecovery.all_finished true hp (fun _ => hc))
