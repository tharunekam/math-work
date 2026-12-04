/- SPDX-License-Identifier: Apache-2.0
Finite case k = 0. Each state lists unread owner masks followed by its two
actual Architect records. The proof stops at the first simultaneous C finish.
-/
import W19FixedBeginning
import W19ExactFinish
namespace W19ExactFinishRegression
open W19PredictedHeader W19FixedOpenings W19GlobalTurns W19FirstEight W19RecordedRoute
  W19FamilyReduction W19FixedPairTurns W19EarlyFamilyFinish W19FixedBeginning
private abbrev F := HeaderReader.first

private def c9 : Opened := ⟨[[S,S,S,T,T,F,F,F,F],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def b10 : Opened := ⟨[[],[S],[T]],[2,0,1],[2,1,3]⟩
private def c11 : Opened := ⟨[[S,S,T,T,F,F,F,F],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def b12 : Opened := ⟨[[S],[],[T]],[2,0,1],[2,1,3,1]⟩
private def c13 : Opened := ⟨[[S,T,T,F,F,F,F],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def b14 : Opened := ⟨[[],[],[T]],[2,0,1],[2,1,3,1]⟩
private def c15 : Opened := ⟨[[T,T,F,F,F,F],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def b16 : Opened := ⟨[[],[T],[]],[2,0,1,0],[2,1,3,1,1,0]⟩
private def c17 : Opened := ⟨[[T,F,F,F,F],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def b18 : Opened := ⟨[[F,F,T,F,F],[],[]],[2,0,1,0,5],[2,1,3,1,1,0,1]⟩
private def a19 : Opened := ⟨[[],[T],[T]],[2,1,3],[2,1,3]⟩
private def c20 : Opened := ⟨[[F,F,F,F],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def b21 : Opened := ⟨[[F,T,F,F],[],[]],[2,0,1,0,5],[2,1,3,1,1,0,1]⟩
private def a22 : Opened := ⟨[[T,S],[],[T]],[2,1,3,1],[2,1,3,1]⟩
private def b23 : Opened := ⟨[[T,F,F],[],[]],[2,0,1,0,5],[2,1,3,1,1,0,1]⟩
private def a24 : Opened := ⟨[[S],[],[T]],[2,1,3,1],[2,1,3,1]⟩
private def b25 : Opened := ⟨[[F,F],[],[]],[2,0,1,0,5],[2,1,3,1,1,0,1]⟩
private def c26 : Opened := ⟨[[F,F,F],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def a27 : Opened := ⟨[[],[],[T]],[2,1,3,1],[2,1,3,1]⟩
private def c28 : Opened := ⟨[[F,F],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def a29 : Opened := ⟨[[],[T,F],[]],[2,1,3,1,1],[2,1,3,1,1,0]⟩
private def c30 : Opened := ⟨[[F],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def a31 : Opened := ⟨[[T],[F],[]],[2,1,3,1,1,0],[2,1,3,1,1,0,1]⟩
private def c32 : Opened := ⟨[[],[],[]],[2,0,1,0,5],[2,0,1,0,5]⟩
private def a33 : Opened := ⟨[[],[F],[]],[2,1,3,1,1,0],[2,1,3,1,1,0,1]⟩

theorem run (g : Fixed 0) (floor : ℕ) (w : RootWin g.f g.pay floor) : Triangle g.pay := by
  have h8 := first8 g floor w
  have h9 := stepC g S c9 (by
    apply headerRoute g.mono (c []) T [[]] (.down T [] (.down S [S,S,S,T,T,F,F,F,F] .stay)) rfl
    · exact ⟨guardedValue (k:=0) (b:=true) (by decide) ⟨_,rfl⟩,guardedValue (k:=0) (b:=true) (by decide) ⟨_,rfl⟩,trivial⟩
    · exact ⟨guardedValue (k:=0) (b:=true) (by decide) ⟨_,rfl⟩,guardedValue (k:=0) (b:=true) (by decide) ⟨_,rfl⟩,trivial⟩) h8
  have h10 := stepB g S b10 (nextLeaf g.mono (b [S]) S _ rfl) h9
  have h11 := stepC g S c11 (nextLeaf g.mono c9 S _ rfl) h10
  have h12 := stepB g S b12 (by
    apply headerRoute g.mono b10 S [[],[T]] (.down S [S] .stay) rfl
    · exact ⟨rfl,trivial⟩
    · exact ⟨guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h11
  have h13 := stepC g S c13 (nextLeaf g.mono c11 S _ rfl) h12
  have h14 := stepB g S b14 (nextLeaf g.mono b12 S _ rfl) h13
  have h15 := stepC g S c15 (nextLeaf g.mono c13 S _ rfl) h14
  have h16 := stepB g S b16 (by
    apply headerRoute g.mono b14 T [[]] (.down S [T] (.down S [] .stay)) rfl
    · exact ⟨guardedValue (k:=0) (b:=true) (by decide) ⟨_,rfl⟩,rfl,trivial⟩
    · exact ⟨guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h15
  have h17 := stepC g T c17 (nextLeaf g.mono c15 T _ rfl) h16
  have h18 := stepB g T b18 (by
    apply headerRoute g.mono b16 T [[],[]] (.down T [F,F,T,F,F] .stay) rfl
    · exact ⟨guardedValue (k:=0) (b:=true) (by decide) ⟨_,rfl⟩,trivial⟩
    · exact ⟨guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h17
  have h19 := stepA g T a19 (nextLeaf g.mono (a [T]) T _ rfl) h18
  have h20 := stepC g T c20 (nextLeaf g.mono c17 T _ rfl) h19
  have h21 := stepB g F b21 (nextLeaf g.mono b18 F _ rfl) h20
  have h22 := stepA g F a22 (by
    apply headerRoute g.mono a19 T [[],[T]] (.down F [T,S] .stay) rfl
    · exact ⟨guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩
    · exact ⟨guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h21
  have h23 := stepB g F b23 (nextLeaf g.mono b21 F _ rfl) h22
  have h24 := stepA g T a24 (nextLeaf g.mono a22 T _ rfl) h23
  have h25 := stepB g T b25 (nextLeaf g.mono b23 T _ rfl) h24
  have h26 := stepC g F c26 (nextLeaf g.mono c20 F _ rfl) h25
  have h27 := stepA g S a27 (nextLeaf g.mono a24 S _ rfl) h26
  have h28 := stepC g F c28 (nextLeaf g.mono c26 F _ rfl) h27
  have h29 := stepA g S a29 (by
    apply headerRoute g.mono a27 T [[]] (.down S [T,F] (.down S [] .stay)) rfl
    · exact ⟨guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,rfl,trivial⟩
    · exact ⟨guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h28
  have h30 := stepC g F c30 (nextLeaf g.mono c28 F _ rfl) h29
  have h31 := stepA g S a31 (by
    apply headerRoute g.mono a29 T [[F],[]] (.down S [T] .stay) rfl
    · exact ⟨guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩
    · exact ⟨guardedValue (k:=0) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h30
  have h32 := stepC g F c32 (nextLeaf g.mono c30 F _ rfl) h31
  have h33 := stepA g T a33 (nextLeaf g.mono a31 T _ rfl) h32
  let anyRecords : W19ExactChoices.Family :=
    ⟨g.f,g.mono,W19LateControlDigits.leftDigits 0,W19LateControlDigits.rightDigits 0,
      g.pay,g.bad,g.only⟩
  exact W19ExactFinish.finish anyRecords a33 b25 c32 _ (by simp [c32]) h33

end W19ExactFinishRegression
