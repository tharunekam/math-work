import W51CoverageData0
import W51CoverageData1
import W51CoverageData2
import W51CoverageData3
import W51CoverageData4
import W51CoverageData5
import W51CoverageData6
import W51CoverageData7
import W51CoverageData8
import W51CoverageData9
import W51CoverageData10
import W51CoverageData11
import W51CoverageData12
import W51CoverageData13
import W51CoverageData14
import W51CoverageData15

/-! Concatenating independent arithmetic certificates establishes the
row, the preceding seven center ticks, and the complete set of observations
at each checkpoint. A checkpoint at time T has processed ages below T. -/

namespace W51.CenterCoverage.Chain
open W51.CenterCoverage

def age (i : Nat) := (0x3159f8acec5006277b0fbd85dec1ef6077affbd7ddebdef5e77aefbd75deb9ef5c77adfbd6ddeb5ef5a77acfbd65deb1ef5877abfbd5ddeadef5677aafbd55dea9ef5477a9fbd4ddea5ef5277a8fbd45dea1ef5077a7fbd3dde9def4e77a6fbd35de99ef4c77a5fbd2dde95ef4a77a4fbd25de91ef4877a3fbd1dde8def4677a2fbd17dd8b00450022401100087004300214010800830041002040100007e003e001e800f00076003a001c800e0006e0036001a800d0006600320018800c0005e002e0016800b00056002a0014800a0004e002600128009000460022001080080003e001e000e800700036001a000c80060002c0014000900040001c000c000500020000c000400010000000 >>> (17*i))%131072

def checkpoint (i : Nat) : Sample :=
  match i/8 with
  | 0 => W51.CenterCoverage.Data0.get (i%8)
  | 1 => W51.CenterCoverage.Data1.get (i%8)
  | 2 => W51.CenterCoverage.Data2.get (i%8)
  | 3 => W51.CenterCoverage.Data3.get (i%8)
  | 4 => W51.CenterCoverage.Data4.get (i%8)
  | 5 => W51.CenterCoverage.Data5.get (i%8)
  | 6 => W51.CenterCoverage.Data6.get (i%8)
  | 7 => W51.CenterCoverage.Data7.get (i%8)
  | 8 => W51.CenterCoverage.Data8.get (i%8)
  | 9 => W51.CenterCoverage.Data9.get (i%8)
  | 10 => W51.CenterCoverage.Data10.get (i%8)
  | 11 => W51.CenterCoverage.Data11.get (i%8)
  | 12 => W51.CenterCoverage.Data12.get (i%8)
  | 13 => W51.CenterCoverage.Data13.get (i%8)
  | 14 => W51.CenterCoverage.Data14.get (i%8)
  | 15 => W51.CenterCoverage.Data15.get (i%8)
  | _ => initial

def Good (i : Nat) : Prop := age i≤age (i+1) ∧
  run (age (i+1)-age i) (age i) (checkpoint i)=checkpoint (i+1)

instance (i : Nat) : Decidable (Good i) := by unfold Good; infer_instance

theorem reaches (i : Nat) (certified : ∀ j, j<i → Good j) :
    run (age i) 0 initial=checkpoint i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨order,step⟩ := certified i (by omega)
    let n := age (i+1)-age i
    have splitTime : age (i+1)=age i+n := by dsimp [n]; omega
    calc
      run (age (i+1)) 0 initial = run (age i+n) 0 initial :=
        congrArg (fun t => run t 0 initial) splitTime
      _ = run n (age i) (run (age i) 0 initial) := by
        simpa only [Nat.zero_add] using run_add (age i) n 0 initial
      _ = run n (age i) (checkpoint i) :=
        congrArg (run n (age i)) (ih (fun j hj => certified j (by omega)))
      _ = checkpoint (i+1) := step

#print axioms age
#print axioms checkpoint
#print axioms Good
#print axioms reaches
end W51.CenterCoverage.Chain
