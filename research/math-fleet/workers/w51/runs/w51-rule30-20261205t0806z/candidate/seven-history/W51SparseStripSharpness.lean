import W51FourteenStrip

/-! Exact periodic counterexamples to a stronger *fourteen-cell strip*
forcing statement. The prescribed center and exterior boundary are
independent inputs. No singleton initial condition is asserted. -/
namespace W51.SparseStripSharpness
open W51.FourteenStrip

structure Tape where
  word : Nat
  period : Nat
  boundary : Nat
  packedRows : Nat
  length : Nat

def color (tape : Tape) (t : Nat) : Bool := tape.word.testBit (t%tape.period)
def outside (tape : Tape) (t : Nat) : Bool := tape.boundary.testBit (t%tape.length)
def atRow (tape : Tape) (t : Nat) : Nat := (tape.packedRows >>> (14*(t%tape.length)))%2^14

def strip (tape : Tape) : Prop := ∀ t,
  atRow tape (t+1)=tick (color tape t) (outside tape t) (atRow tape t)

theorem replay (d : Tape) (positive : 0<d.length) (divides : d.period ∣ d.length)
    (table : ∀ i : Fin d.length,
      atRow d (i.val+1)=tick (color d i.val) (outside d i.val) (atRow d i.val)) : strip d := by
  intro t
  let i : Fin d.length := ⟨t%d.length,Nat.mod_lt _ positive⟩
  have result := table i
  change atRow d (t%d.length+1)=tick (color d (t%d.length)) (outside d (t%d.length))
    (atRow d (t%d.length)) at result
  unfold atRow color outside at result ⊢
  have wrap : (t%d.length+1)%d.length=(t+1)%d.length := by
    exact Nat.mod_add_mod _ _ _
  rw [wrap,Nat.mod_mod_of_dvd _ divides,Nat.mod_mod] at result
  exact result

def t23 : Tape :=
  ⟨0x7efffe,23,0x4800000000001006025234000000,0x1280dafe2a47ab52a8daae2aa06a80aafeaa4aab6a98aac1a97c632085be0c4be0e4be76908adeea2a6b9b19c5c20cfbe11903c3f9792d2d95a23478572f53935938c04170fd3e4d90e2de76270bb3e9851c0dcfd4e436745080dec14a0369f8ac9ea1ca7ce8966ed0a63e704b3f684880ee7e672705b3cc59e0c1017dfd224d076008b01e9fca24e9b66c50a0de0148036ff8a49e0ec9e612701b3fc5920c37e04900edfe62470748081fec24a076808afee9266db0945e37485360d8be2e9065df0225c7b4098fec1,115⟩

private theorem table23 : ∀ i : Fin 115,
    atRow t23 (i.val+1)=tick (color t23 i.val) (outside t23 i.val) (atRow t23 i.val) := by
  decide +kernel

theorem strip23 : strip t23 := replay t23 (by decide) (by decide) table23

theorem center23 (t : Nat) : color t23 (t+23)=color t23 t := by
  change Nat.testBit 0x7efffe ((t+23)%23)=Nat.testBit 0x7efffe (t%23)
  rw [Nat.add_mod_right]

theorem white_phases23 : ∀ i : Fin 23, color t23 i.val=false ↔ i.val=0 ∨ i.val=16 := by
  decide +kernel

theorem mismatch23 : color t23 69=false ∧
    (atRow t23 69).testBit 0≠(atRow t23 (69+23)).testBit 0 := by decide +kernel

def t47 : Tape :=
  ⟨0x7fbff7fffffe,47,0x4000000000000000140800008008c52140001111200000,0x7bf89921c3bcf9964030ff812403b7fa892aed9a622b07a809afec64a0b5be8c4ae0eabe6a90a6deb14a8369f8ac9ea1ca7ce8966ed0915edd4a236bb8999ec2ca0617f0093f1d9022dfba244777733338585f40c8fe1e47cb4968ed1d15cdd4e236bb8999ec2ca0617f0093f1d9022d07a3f2b93a9d9acc2a17abd284da0e29e7a272bb3a4598f42e57a75208dbee24a78eb211843c004fff6448b4ee8111c3dcf94e436b78989e2ecba614700f3f65930c38179fd224d8762f30538039fc4240fb41287daf22a87aaf2a13a9d9acc2a17abd284da0e29e7a272873a7398842ef7a652b0d85e20cb9e19cbc169731d05cd0ce0167030805eff4a48e76e7310583cc04e00e7fe72493b6d98a2c17a012bfda922ad7aa12abdaaa2aa7aa92aadaaa2aa06a80aafeaa4aab6a98aac1aa02abfaa92a6da8a2aebaa69ab1c68206fbca44eb75188dc1e202,188⟩

private theorem table47 : ∀ i : Fin 188,
    atRow t47 (i.val+1)=tick (color t47 i.val) (outside t47 i.val) (atRow t47 i.val) := by
  decide +kernel

theorem strip47 : strip t47 := replay t47 (by decide) (by decide) table47

theorem center47 (t : Nat) : color t47 (t+47)=color t47 t := by
  change Nat.testBit 0x7fbff7fffffe ((t+47)%47)=Nat.testBit 0x7fbff7fffffe (t%47)
  rw [Nat.add_mod_right]

theorem white_phases47 : ∀ i : Fin 47, color t47 i.val=false ↔ i.val=0 ∨ i.val=27 ∨ i.val=38 := by
  decide +kernel

theorem mismatch47 : color t47 94=false ∧
    (atRow t47 94).testBit 0≠(atRow t47 (94+47)).testBit 0 := by decide +kernel

#print axioms replay
#print axioms strip23
#print axioms center23
#print axioms white_phases23
#print axioms mismatch23
#print axioms strip47
#print axioms center47
#print axioms white_phases47
#print axioms mismatch47
end W51.SparseStripSharpness
