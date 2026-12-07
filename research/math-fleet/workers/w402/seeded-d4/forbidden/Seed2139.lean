import OrientedMemo
import CloseWhen
import NegativeCheck

/-! Complete finite rooted certificate for marked diagram 2139. -/
namespace W402.Seeded.Diagram2139
open W402.GrowthProgram W402.ConcreteMemo W402.MemoProof

def root : Board := ⟨13, 0x1000010000004000080000400000a000902000a040100a0002500040900014000024⟩

def edges : List (Nat × Nat) := [(2, 0), (3, 2), (4, 1), (4, 3), (5, 0), (6, 1), (7, 3), (7, 5), (8, 6), (9, 5), (10, 2), (11, 6), (12, 4)]

def pivotWord (index : Nat) : Nat :=
  if index = 0 then 0x0e37b596cba5b2b020c85946424ea4d24ea493994d244aa97089368a26011017241a68090990db6454491531b65b1247c8c36de040254a9b75b72830976db5d0f3db6b819d32084574bf48819004926441694105b5c6c8b6882c56d7080072489802db58052b6eb75b5cb0c2a64941228a8401498092540920136d46db75badb70474b2dba924f5758c342e152b18747b948b81701949acc31d0da0e925920b8c40d5b77328886da100114e15da2dc5b921d276925b00a4b32a3b154516ed6bdb66d8804d921940232db8b46bbd562bec88e0c879dc2ad6947040dd640185546db9248cb20aa1b41bced0315702b2b1536fcdb3f2b8a05dc3f29d6dc99fddf80195a805259db695c61911dfd34d6c076df6c3e95ada61f6f5d56db580fb93369265fbc7f24d977787308 else 0

def noReference (_ : Nat) : Nat := 0x7fffff0000

def includeLong (position : Nat) : Bool :=
  (0x1f4df1ff9b01880ffc61f3a783ff802ffe8faf1b38c02edc642ac801100002203d07058001017f1c74343f241b4068a8e4209092000f68300000632009018000100000d03432482f0c3fd2f9ffefcc8b1c48ba14120008230e10068c4473f010cc3807000 : Nat).testBit position

def base : Program Board (Nat → Nat) :=
  {W402.OrientedMemo.orientedProgram (fun _ => false) includeLong pivotWord noReference with
    embeds := fun _ _ _ => false}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : (base.closeWhen W402.Seeded.Negative2467.contains).check
    10 root 803 2381 = true := by
  decide +kernel

end W402.Seeded.Diagram2139

#print axioms W402.Seeded.Diagram2139.checked
