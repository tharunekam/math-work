import W51StripSignal

namespace W51.Signal47
open W51.StripSignal

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def blocks : Blocks :=
  ⟨13,188,47,141,0x7fbff7fffffe,8706,
    (fun b => if b then 0x22027bf89921c3bcf9964030ff81240377f88921ed8262070408001fc024ffb4928edae62a706880aefea64a0b6be8a91e9dcaccea1667d0895e1d48236fb8929e3ac84610f0013ffd9122d3ba044777733338585f40c8fe1e47cb4968ed1d15cdd4e2367b8b29e5ac8c611703d3f4d90e2de7a272b73ab39a842af7a65290dade2a27a072bf3a259bb42457b75288d9ee2ca796b2d1863c004fff6448b4ee8111c3dcf94e436b78989e2ecba614700f3f65930c38179fd224d8762f30538039fc4240fb41287daf22a87aaf2a13a9d9acc2a17abd284da0e2be7a272873af398842ef7a652b0d85e20cbbe194bc0e9711d3dcd94e2d67630b05e3f4848ef6e5310d83cc04e00e7fe72493b6d98a2c17a012bfda922ad7aa12abdaaa2aa7aa92aadaaa2aa7aa92aadaaa2aa06a80aa01a802affa892aeda8a2aebaa69a71c4820efbca44eb75188dc1e202 else 0x22027bf89921c3bcf9964030ff81240377f88921ed8262070408001fc024ffb49281dac22a07abf2a93a9d9acc2a17abd284da0e2be7a272873af398842ef7a652b0d85e20cbbe194bc0e9711d3dcd94e2d67630b05e3f4848ef6e5310d83cc04e00e7fe724b3b6398b9c14200fbf12903adf9a242bb7a852a0dabe2a27a872af3aa59a742b37a85280dafe2927a3b2b9869c09cfece49676308b81e2fcba4e9b65c5020dc7e2f2788721f38259fb4098f1c1020307f8092fed92623b0798042fcfa412b43a8f9ae42ab7a852a0dabe2a27a872af3aa59ab4298fac1297dad22a3ba79989c21cf821207dbf224878ef211383d9f942437b78989e41cb7ce8965ed0263c704080c1fe024bfb6498b6c18a01ebf4a936ad8aa1eab4aab6aa8aa9eaacaa8eaae6a90aadea94aa36a98aac1aa02a7fa892aeda8a2aebaa69a71c4820efbca44eb75188dc1e202),
    (fun b => if b then 0x4004080000800000128020008008c49100211111121410 else 0x4004012440084201204008110001200000200088410410)⟩

private def step (b : Bool) (j : Nat) : Prop :=
  value blocks b (j+1)=W51.WideStrip.next blocks.n (color blocks j)
    ((blocks.exterior b).testBit j) (value blocks b j)

private instance (b : Bool) (j : Nat) : Decidable (step b j) := by
  unfold step
  infer_instance

private theorem table_false_0_47 : ∀ i : Fin 47, step false (0+i.val) :=
  by decide +kernel

private theorem table_false_47_47 : ∀ i : Fin 47, step false (47+i.val) :=
  by decide +kernel

private theorem table_false_0_94 : ∀ i : Fin 94, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_47 table_false_47_47

private theorem table_false_94_47 : ∀ i : Fin 47, step false (94+i.val) :=
  by decide +kernel

private theorem table_false_141_47 : ∀ i : Fin 47, step false (141+i.val) :=
  by decide +kernel

private theorem table_false_94_94 : ∀ i : Fin 94, step false (94+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_94_47 table_false_141_47

private theorem table_false_0_188 : ∀ i : Fin 188, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_94 table_false_94_94

private theorem table_true_0_47 : ∀ i : Fin 47, step true (0+i.val) :=
  by decide +kernel

private theorem table_true_47_47 : ∀ i : Fin 47, step true (47+i.val) :=
  by decide +kernel

private theorem table_true_0_94 : ∀ i : Fin 94, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_47 table_true_47_47

private theorem table_true_94_47 : ∀ i : Fin 47, step true (94+i.val) :=
  by decide +kernel

private theorem table_true_141_47 : ∀ i : Fin 47, step true (141+i.val) :=
  by decide +kernel

private theorem table_true_94_94 : ∀ i : Fin 94, step true (94+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_94_47 table_true_141_47

private theorem table_true_0_188 : ∀ i : Fin 188, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_94 table_true_94_94

theorem checked : Checked blocks := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩
  · intro b; cases b <;> decide +kernel
  · intro b; cases b <;> decide +kernel
  · intro b j
    change step b j.val
    have fit : j.val<188 := by simpa only [blocks] using j.isLt
    cases b with
    | false => simpa only [Nat.zero_add] using (table_false_0_188 ⟨j.val,fit⟩)
    | true => simpa only [Nat.zero_add] using (table_true_0_188 ⟨j.val,fit⟩)
  · intro b; cases b <;> decide +kernel

theorem aperiodic : ¬EventuallyPeriodic (masked blocks powers) :=
  preserves_aperiodicity blocks checked powers powers_aperiodic

theorem blocked : ∀ b, Blocked blocks b (if b then 4 else 4) := by
  intro b; cases b <;> decide +kernel

#print axioms checked
#print axioms aperiodic
#print axioms blocked
end W51.Signal47
