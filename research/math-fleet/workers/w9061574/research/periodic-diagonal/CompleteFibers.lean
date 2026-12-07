import AffineFiber

namespace Erdos203Work.PeriodicDiagonal

def fifteen : Fin 15 → AffineFiber :=
  ![⟨5,2,1,3,3,4⟩,
    ⟨7,3,2,1,2,6⟩,
    ⟨37,2,1,26,28,36⟩,
    ⟨1297,100,239,4,320,648⟩,
    ⟨17,3,14,1,7,16⟩,
    ⟨98801,3,6174,1,98799,98800⟩,
    ⟨43,3,27,1,0,42⟩,
    ⟨31,3,24,1,25,30⟩,
    ⟨13,2,1,4,8,12⟩,
    ⟨97,25,17,35,40,48⟩,
    ⟨19,2,1,13,10,18⟩,
    ⟨2467,2,1,547,274,2466⟩,
    ⟨46441,11561,3858,3667,2150,3870⟩,
    ⟨73,25,4,3,11,36⟩,
    ⟨541,2,1,104,435,540⟩]

set_option exponentiation.threshold 100000 in
set_option maxRecDepth 8192 in
theorem fifteen_valid : ∀ i : Fin 15,
    (fifteen i).Valid enlargedModulus middleResidue := by decide

def fourthModulus : ℕ := 21446403769481187309058488331222107520450901987919438510
def fourthResidue : ℕ := 6624304891442473520361023103181260045804081973340170543

def fourthExtras : Fin 9 → AffineFiber :=
  ![⟨11,2,1,8,3,10⟩,
    ⟨61,2,1,6,35,60⟩,
    ⟨101,2,1,69,88,100⟩,
    ⟨181,2,1,56,55,180⟩,
    ⟨241,49,95,91,44,120⟩,
    ⟨311,289,11,82,102,155⟩,
    ⟨1171,2,1,155,544,1170⟩,
    ⟨1201,229,283,97,214,300⟩,
    ⟨6781,2,1,1016,5761,6780⟩]

set_option exponentiation.threshold 100000 in
set_option maxRecDepth 8192 in
theorem fifteen_valid_fourth : ∀ i : Fin 15,
    (fifteen i).Valid fourthModulus fourthResidue := by decide

set_option exponentiation.threshold 100000 in
set_option maxRecDepth 8192 in
theorem fourth_extras_valid : ∀ i : Fin 9,
    (fourthExtras i).Valid fourthModulus fourthResidue := by decide

def PrimeFiberHit (k l : ℕ) : Prop :=
  ∃ i : Fin 15, (fifteen i).Hit k l

def FourthFiberHit (k l : ℕ) : Prop :=
  PrimeFiberHit k l ∨ ∃ i : Fin 9, (fourthExtras i).Hit k l

theorem fifteen_protected {k l : ℕ} (h : PrimeFiberHit k l) :
    Protected enlargedModulus middleResidue (2 ^ k * 3 ^ l) := by
  obtain ⟨i, hi⟩ := h
  exact (fifteen i).protected_of_hit (fifteen_valid i) hi

theorem fourth_protected {k l : ℕ} (h : FourthFiberHit k l) :
    Protected fourthModulus fourthResidue (2 ^ k * 3 ^ l) := by
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact (fifteen i).protected_of_hit (fifteen_valid_fourth i) hi
  · exact (fourthExtras i).protected_of_hit (fourth_extras_valid i) hi

end Erdos203Work.PeriodicDiagonal
