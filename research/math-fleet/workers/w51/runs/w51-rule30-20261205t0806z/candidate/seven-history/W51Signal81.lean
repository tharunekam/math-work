import W51StripSignal

namespace W51.Signal81
open W51.StripSignal

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def blocks : Blocks :=
  ⟨17,324,81,162,0x1feff7ffffbfffffffffe,194497,
    (fun b => if b then 0x2f7c1652030dbf5e2934bad8e9a1e6c72717073d3084dbef6291305dd80222fc7ba4099b41c287cfaf212a87da9f22ac87a96f2a313a85d9a0cc281606fd00a4dfe762488bb61e98bcac14ea00e6bf10a903ead04aa00eabfe6a890aa6deab14aa836a9f8aac9eaa1caa7cea8966aed0a915eadd4aa236a078a809ea01cabfcea4966b6d0a515e8dd4ae2369078adf2e8c86661f0b025e80749ff36c9388ed9ee62ca706173f03393f59d93422d8fba1e447277707333085841f40fc8fe4ee4766748b08ee81e66fc70a4f3eb63918b9dc1422037bbf89992ec2d117a03d2b04dabf62a93068380af9fea424ab7b69898ac1c1a0202007f80092ffed892621db04228007afff2a493ab5d9a8cc2ae17aabd2a84daa0e2abe7aa272abb3aa459a8f42ae57aa752a08da81e2a027a8072aff3a9259a3b428457af752888da1ee2bca7a96b2ad18663c0b04fe5f648c8b616e8bd11e23dc8794ef2d648630ef05d13f43d93794384379cf89c12ecc3a61047000f3f01393fd9d24c23b60798bf2c193602d90062dff0624807b6fc98a41c1b4202807fac092a01da8022a007a9ff2ac93aa1d9a7cc2896061d00bcdfe4e248e7b6109883ec104a01f6bfc8a921eadbcaa04eabf66aa50aa0dea814aa036a9f8aac9eaa1caa7cea8966aed0a915eadd4aa236a078a809ea01cabfcea4966b6d0a515e8dd4ae2369078adf2e8c86661f0b025e80749ff36c9388ed9ee62ca706173f03393f59d93422d8fba1e447277707333085841f40fc8fe4ee4b66758b08c181e02fc0064c00b60018bffc149200edbfe6290b06d180a02feb7a4ab2b6a868aaf1ea65cab0cea81668030aff8192402db7fa28927aed92a62dab062a807aaff2aa486ab40aa8feaae4aaa76aa88aaa1eaabcaaa4eaa8e6aa10aa83eaa04aabf6aa48aa8eeaae66aa70aa73ea884aa1f6abc8aa21eabbcaa44ea8f66a130abd81a9402837faf89292edada62a2b067a8092afedaa4a2ab606a8bf1ae25c6474f07365f38b48418ef7c1 else 0x2f7c1652030dbf5e2934bad8e9a1e6c72717073d3084dbef6291305dd80222fc7ba4099b41c287cfaf212a87da9f22ac87a96f2a313a85d9a0cc281606fd00a4dfe762488bb61e98bcac14ea00e6bf10a903ead04aa00eabfe6a890aa6deab14aa836a9f8aac9eaa1caa7cea8966aed0a915eadd4aa236a078a809ea01cabfcea4966b6d0a515e8dd4ae2369078adf2e8c86661f0b025e80749ff36c9388ed9ee62ca706173f03393f59d93422d8fba1e447277707333085841f40fc8fe4ee4b66758b08c181e02fc0064c00b60018bffc149200edbfe6292706d080a3efeb4a4a8eb6ae68aa71ea73ca884eaef669130a3d81b9402437f8f89212ed83a62f9b064280b7afc52a40dab7e2a827aac72aaf3aaa59aa742ab37aa852a80daafe2a927aa3b2ab986a9c0a9cfeace4a9676a308ab81ea9fca824ea0766bf30a485eb6f4a3136b838a9f9e9c9cacecea116603d0bf95e92d4ada3662b8b069e3f1cb93ce2d96462d0f063e5f040c80fe1fe90249dfb6cc98961c1d02015fbfd4990d6c3e317a783272f8486401f0fc25e4074b7f368938aed9ea62cab061a3f02b93fa2d92862daf062a5f060c80be1fe9024adfb61498836c1f8a009ebf1ca93cead966a1d0abcdeaa14aa036a9f8aac9eaa1caa7cea8966aed0a915eadd4aa236a078a809ea01cabfcea49668ed0a115ebdd4a223687b8af29ea5acab46198f02c13f97d92322d85ba2f44788f721e53bcb59218c3bc1744fd0f64de50e10de73e2704bb30e98411c003cfc04e4ff6749308ed81e62fcb064d80b64018b7fc189201edbf26293b06d980a02feb7a4ab2b6a868aaf1ea65cab0cea81668030aff8192402db7fa28927aed92a62dab062a807aaff2aa486ab40aa8feaae4aaa76aa88aaa1eaabcaaa4eaa8e6aa10aa83eaa04aabf6aa48aa8eeaae66aa70aa73ea884aa1f6abc8aa21eabbcaa44ea8f66a130abd81a9402837faf89292edada62a2b067a8092afedaa4a2ab606a8bf1ae25c6474f07365f38b48418ef7c1),
    (fun b => if b then 0x800001800801840000208409004820100240021001001124020061000020481041000008104a8 else 0x800001800801840000808000120400420828804002889030080801200108181041000008104a8)⟩

private def step (b : Bool) (j : Nat) : Prop :=
  value blocks b (j+1)=W51.WideStrip.next blocks.n (color blocks j)
    ((blocks.exterior b).testBit j) (value blocks b j)

private instance (b : Bool) (j : Nat) : Decidable (step b j) := by
  unfold step
  infer_instance

private theorem table_false_0_40 : ∀ i : Fin 40, step false (0+i.val) :=
  by decide +kernel

private theorem table_false_40_41 : ∀ i : Fin 41, step false (40+i.val) :=
  by decide +kernel

private theorem table_false_0_81 : ∀ i : Fin 81, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_40 table_false_40_41

private theorem table_false_81_40 : ∀ i : Fin 40, step false (81+i.val) :=
  by decide +kernel

private theorem table_false_121_41 : ∀ i : Fin 41, step false (121+i.val) :=
  by decide +kernel

private theorem table_false_81_81 : ∀ i : Fin 81, step false (81+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_81_40 table_false_121_41

private theorem table_false_0_162 : ∀ i : Fin 162, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_81 table_false_81_81

private theorem table_false_162_40 : ∀ i : Fin 40, step false (162+i.val) :=
  by decide +kernel

private theorem table_false_202_41 : ∀ i : Fin 41, step false (202+i.val) :=
  by decide +kernel

private theorem table_false_162_81 : ∀ i : Fin 81, step false (162+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_162_40 table_false_202_41

private theorem table_false_243_40 : ∀ i : Fin 40, step false (243+i.val) :=
  by decide +kernel

private theorem table_false_283_41 : ∀ i : Fin 41, step false (283+i.val) :=
  by decide +kernel

private theorem table_false_243_81 : ∀ i : Fin 81, step false (243+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_243_40 table_false_283_41

private theorem table_false_162_162 : ∀ i : Fin 162, step false (162+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_162_81 table_false_243_81

private theorem table_false_0_324 : ∀ i : Fin 324, step false (0+i.val) :=
  W51.StripTemplates.join_checks (step false) table_false_0_162 table_false_162_162

private theorem table_true_0_40 : ∀ i : Fin 40, step true (0+i.val) :=
  by decide +kernel

private theorem table_true_40_41 : ∀ i : Fin 41, step true (40+i.val) :=
  by decide +kernel

private theorem table_true_0_81 : ∀ i : Fin 81, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_40 table_true_40_41

private theorem table_true_81_40 : ∀ i : Fin 40, step true (81+i.val) :=
  by decide +kernel

private theorem table_true_121_41 : ∀ i : Fin 41, step true (121+i.val) :=
  by decide +kernel

private theorem table_true_81_81 : ∀ i : Fin 81, step true (81+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_81_40 table_true_121_41

private theorem table_true_0_162 : ∀ i : Fin 162, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_81 table_true_81_81

private theorem table_true_162_40 : ∀ i : Fin 40, step true (162+i.val) :=
  by decide +kernel

private theorem table_true_202_41 : ∀ i : Fin 41, step true (202+i.val) :=
  by decide +kernel

private theorem table_true_162_81 : ∀ i : Fin 81, step true (162+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_162_40 table_true_202_41

private theorem table_true_243_40 : ∀ i : Fin 40, step true (243+i.val) :=
  by decide +kernel

private theorem table_true_283_41 : ∀ i : Fin 41, step true (283+i.val) :=
  by decide +kernel

private theorem table_true_243_81 : ∀ i : Fin 81, step true (243+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_243_40 table_true_283_41

private theorem table_true_162_162 : ∀ i : Fin 162, step true (162+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_162_81 table_true_243_81

private theorem table_true_0_324 : ∀ i : Fin 324, step true (0+i.val) :=
  W51.StripTemplates.join_checks (step true) table_true_0_162 table_true_162_162

theorem checked : Checked blocks := by
  refine ⟨by decide,by decide,by decide,?_,?_,?_,by decide,?_⟩
  · intro b; cases b <;> decide +kernel
  · intro b; cases b <;> decide +kernel
  · intro b j
    change step b j.val
    have fit : j.val<324 := by simpa only [blocks] using j.isLt
    cases b with
    | false => simpa only [Nat.zero_add] using (table_false_0_324 ⟨j.val,fit⟩)
    | true => simpa only [Nat.zero_add] using (table_true_0_324 ⟨j.val,fit⟩)
  · intro b; cases b <;> decide +kernel

theorem aperiodic : ¬EventuallyPeriodic (masked blocks powers) :=
  preserves_aperiodicity blocks checked powers powers_aperiodic

theorem blocked : ∀ b, Blocked blocks b (if b then 3 else 3) := by
  intro b; cases b <;> decide +kernel

#print axioms checked
#print axioms aperiodic
#print axioms blocked
end W51.Signal81
