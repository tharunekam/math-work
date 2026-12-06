import W51StripSignal

namespace W51.Signal23
open W51.StripSignal

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def blocks : Blocks :=
  ⟨13,115,23,92,0x7efffe,16065,
    (fun b => if b then 0xfb052803aff9a442b4fa812ac3aaf9aa42a77ab32a5868c0a601b0028004000fffc924edb6628706f3f18482f6f65110ddde2227b072bf3a259bb42457b75288d81e20278072ff392593b4398f2c10603f004800effd124ddb62287bac99aec2917a3d284daf629306380b9fe4248fb612883ae0467f70253c759f34258f741337d85200db7e2b27a8729f3a259bb42457b75288d81e27cbb21987c0097fed1263db062807afc9a41c74208fbee44a776888a1ee8266fb0a45eb7485360d8be2e9065df0225c7b4098fec1 else 0xfb052803aff9a442b4fa812afdaa4c6b60a301b8029ff9c92ced8e62e7050803efc4a40eb7e6890addea22687b1f28086f1f13c8396f9d12cdd9622d07a3f279389d9ecc0a171bd3c4d20e07e7f2713b339879c09cfdce4ce76108bded94a436b78a89e81cafce8966ed0a63e704b3f684880eefe652703b3c459f741337385040d0fe1e4bcb6a18a7c1b20287f809201d8022007bff24938ed91143dd794d1d632307b8099fec246075008dfee24a076808afee92663b0845ef74a5360d8be2e9065df0225c7b4098fec1),
    (fun b => if b then 0x25012840900000818064000100 else 0x210010012002504010400048080)⟩

private def step (b : Bool) (j : Nat) : Prop :=
  value blocks b (j+1)=W51.WideStrip.next blocks.n (color blocks j)
    ((blocks.exterior b).testBit j) (value blocks b j)

private instance (b : Bool) (j : Nat) : Decidable (step b j) := by
  unfold step
  infer_instance

private theorem table_false_0_57 : ∀ i : Fin 57, step false (0+i.val) :=
  by decide +kernel

private theorem table_false_57_58 : ∀ i : Fin 58, step false (57+i.val) :=
  by decide +kernel

private theorem table_false_0_115 : ∀ i : Fin 115, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_57 table_false_57_58

private theorem table_true_0_57 : ∀ i : Fin 57, step true (0+i.val) :=
  by decide +kernel

private theorem table_true_57_58 : ∀ i : Fin 58, step true (57+i.val) :=
  by decide +kernel

private theorem table_true_0_115 : ∀ i : Fin 115, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_57 table_true_57_58

theorem checked : Checked blocks := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩
  · intro b; cases b <;> decide +kernel
  · intro b; cases b <;> decide +kernel
  · intro b j
    change step b j.val
    have fit : j.val<115 := by simpa only [blocks] using j.isLt
    cases b with
    | false => simpa only [Nat.zero_add] using (table_false_0_115 ⟨j.val,fit⟩)
    | true => simpa only [Nat.zero_add] using (table_true_0_115 ⟨j.val,fit⟩)
  · intro b; cases b <;> decide +kernel

theorem aperiodic : ¬EventuallyPeriodic (masked blocks powers) :=
  preserves_aperiodicity blocks checked powers powers_aperiodic

theorem blocked : ∀ b, Blocked blocks b (if b then 8 else 7) := by
  intro b; cases b <;> decide +kernel

#print axioms checked
#print axioms aperiodic
#print axioms blocked
end W51.Signal23
