import MachineAdapter
import Program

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
    subst z <;> simp [val,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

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
      have align : s'.pc = start+1 := by cases op <;> simpa [s',Op.code,advance] using congrArg (·+1) pc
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
    (pc : s.pc=120) (zero : s.natReg 1=0) (large : 32≤s.natReg 5) :
    ∃ t, W254.Exec (program tour) w o limit 97 s t ∧ t.pc=217 ∧
      (∀ i, i<32 → t.natReg i = s.natReg (s.natReg 5+i)) ∧
      (∀ i, 32≤i → t.natReg i = s.natReg i) := by
  have fits : W254.FitsAt (program tour) 120 (ops.map Op.code) :=
    ⟨(program tour).take 120,[],by cases tour <;> rfl,by cases tour <;> rfl⟩
  have init : Models s s.natReg (s.natReg 5) initial := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro i
    by_cases h : i=5
    · subst i
      simp [initial,val]
    · by_cases h' : i=1
      · subst i
        simpa [initial,val] using zero
      · simp [initial,val,h,h']
  obtain ⟨t,trace,halt,model⟩ := compile_sound large fits pc init final_some w o limit
  refine ⟨t,trace,halt,?_,model.2⟩
  intro i hi
  simpa only [final_cells,val] using model.1 ⟨i,hi⟩

end OMA.TspRecovery.CopyLow
