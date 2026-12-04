/- SPDX-License-Identifier: Apache-2.0
Finite case k = 3. Each state lists unread owner masks followed by its two
actual Architect records. The proof stops at the first simultaneous C finish.
-/
import W19FixedBeginning
namespace W19SingletonThree
open W19PredictedHeader W19FixedOpenings W19GlobalTurns W19FirstEight W19RecordedRoute
  W19FamilyReduction W19FixedPairTurns W19EarlyFamilyFinish W19FixedBeginning
private abbrev F := HeaderReader.first

private def c9 : Opened := ⟨[[S,S,S,T,T,T,T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def b10 : Opened := ⟨[[],[S],[T]],[2,0,1],[2,1,3]⟩
private def c11 : Opened := ⟨[[S,S,T,T,T,T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def b12 : Opened := ⟨[[S],[],[T]],[2,0,1],[2,1,3,1]⟩
private def c13 : Opened := ⟨[[S,T,T,T,T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def b14 : Opened := ⟨[[],[],[T]],[2,0,1],[2,1,3,1]⟩
private def c15 : Opened := ⟨[[T,T,T,T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def b16 : Opened := ⟨[[],[T],[]],[2,0,1,0],[2,1,3,1,1,0]⟩
private def c17 : Opened := ⟨[[T,T,T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def b18 : Opened := ⟨[[T,T,T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,1,3,1,1,0,4]⟩
private def a19 : Opened := ⟨[[],[T],[T]],[2,1,3],[2,1,3]⟩
private def c20 : Opened := ⟨[[T,T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def b21 : Opened := ⟨[[T,T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,1,3,1,1,0,4]⟩
private def a22 : Opened := ⟨[[T],[],[T]],[2,1,3,1],[2,1,3,1]⟩
private def c23 : Opened := ⟨[[T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def b24 : Opened := ⟨[[T,T,F,F,F,F],[],[]],[2,0,1,0,8],[2,1,3,1,1,0,4]⟩
private def a25 : Opened := ⟨[[],[],[T]],[2,1,3,1],[2,1,3,1]⟩
private def c26 : Opened := ⟨[[T,F,F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def b27 : Opened := ⟨[[T,F,F,F,F],[],[]],[2,0,1,0,8],[2,1,3,1,1,0,4]⟩
private def a28 : Opened := ⟨[[],[T],[]],[2,1,3,1,1,0],[2,1,3,1,1,0]⟩
private def c29 : Opened := ⟨[[F,F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def b30 : Opened := ⟨[[F,F,F,F],[],[]],[2,0,1,0,8],[2,1,3,1,1,0,4]⟩
private def a31 : Opened := ⟨[[S,S,S,T,F,F,F,F],[],[]],[2,1,3,1,1,0,4],[2,1,3,1,1,0,4]⟩
private def c32 : Opened := ⟨[[F,F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def a33 : Opened := ⟨[[S,S,T,F,F,F,F],[],[]],[2,1,3,1,1,0,4],[2,1,3,1,1,0,4]⟩
private def c34 : Opened := ⟨[[F,F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def a35 : Opened := ⟨[[S,T,F,F,F,F],[],[]],[2,1,3,1,1,0,4],[2,1,3,1,1,0,4]⟩
private def c36 : Opened := ⟨[[F],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def a37 : Opened := ⟨[[T,F,F,F,F],[],[]],[2,1,3,1,1,0,4],[2,1,3,1,1,0,4]⟩
private def c38 : Opened := ⟨[[],[],[]],[2,0,1,0,8],[2,0,1,0,8]⟩
private def a39 : Opened := ⟨[[F,F,F,F],[],[]],[2,1,3,1,1,0,4],[2,1,3,1,1,0,4]⟩

theorem run (g : Fixed 3) (floor : ℕ) (w : RootWin g.f g.pay floor) : Triangle g.pay := by
  have h8 := first8 g floor w
  have h9 := stepC g S c9 (by
    apply headerRoute g.mono (c []) T [[]] (.down T [] (.down S [S,S,S,T,T,T,T,T,F,F,F,F] .stay)) rfl
    · exact ⟨guardedValue (k:=3) (b:=true) (by decide) ⟨_,rfl⟩,guardedValue (k:=3) (b:=true) (by decide) ⟨_,rfl⟩,trivial⟩
    · exact ⟨guardedValue (k:=3) (b:=true) (by decide) ⟨_,rfl⟩,guardedValue (k:=3) (b:=true) (by decide) ⟨_,rfl⟩,trivial⟩) h8
  have h10 := stepB g S b10 (nextLeaf g.mono (b [S]) S _ rfl) h9
  have h11 := stepC g S c11 (nextLeaf g.mono c9 S _ rfl) h10
  have h12 := stepB g S b12 (by
    apply headerRoute g.mono b10 S [[],[T]] (.down S [S] .stay) rfl
    · exact ⟨rfl,trivial⟩
    · exact ⟨guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h11
  have h13 := stepC g S c13 (nextLeaf g.mono c11 S _ rfl) h12
  have h14 := stepB g S b14 (nextLeaf g.mono b12 S _ rfl) h13
  have h15 := stepC g S c15 (nextLeaf g.mono c13 S _ rfl) h14
  have h16 := stepB g S b16 (by
    apply headerRoute g.mono b14 T [[]] (.down S [T] (.down S [] .stay)) rfl
    · exact ⟨guardedValue (k:=3) (b:=true) (by decide) ⟨_,rfl⟩,rfl,trivial⟩
    · exact ⟨guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h15
  have h17 := stepC g T c17 (nextLeaf g.mono c15 T _ rfl) h16
  have h18 := stepB g T b18 (by
    apply headerRoute g.mono b16 T [[],[]] (.down T [T,T,T,T,F,F,F,F] .stay) rfl
    · exact ⟨guardedValue (k:=3) (b:=true) (by decide) ⟨_,rfl⟩,trivial⟩
    · exact ⟨guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h17
  have h19 := stepA g T a19 (nextLeaf g.mono (a [T]) T _ rfl) h18
  have h20 := stepC g T c20 (nextLeaf g.mono c17 T _ rfl) h19
  have h21 := stepB g T b21 (nextLeaf g.mono b18 T _ rfl) h20
  have h22 := stepA g T a22 (by
    apply headerRoute g.mono a19 T [[],[T]] (.down T [T] .stay) rfl
    · exact ⟨guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩
    · exact ⟨guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h21
  have h23 := stepC g T c23 (nextLeaf g.mono c20 T _ rfl) h22
  have h24 := stepB g T b24 (nextLeaf g.mono b21 T _ rfl) h23
  have h25 := stepA g T a25 (nextLeaf g.mono a22 T _ rfl) h24
  have h26 := stepC g T c26 (nextLeaf g.mono c23 T _ rfl) h25
  have h27 := stepB g T b27 (nextLeaf g.mono b24 T _ rfl) h26
  have h28 := stepA g T a28 (by
    apply headerRoute g.mono a25 T [[]] (.down T [T] (.down T [] .stay)) rfl
    · exact ⟨guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩
    · exact ⟨guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h27
  have h29 := stepC g T c29 (nextLeaf g.mono c26 T _ rfl) h28
  have h30 := stepB g T b30 (nextLeaf g.mono b27 T _ rfl) h29
  have h31 := stepA g S a31 (by
    apply headerRoute g.mono a28 T [[],[]] (.down S [S,S,S,T,F,F,F,F] .stay) rfl
    · exact ⟨guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩
    · exact ⟨guardedValue (k:=3) (b:=false) (by decide) ⟨_,rfl⟩,trivial⟩) h30
  have h32 := stepC g F c32 (nextLeaf g.mono c29 F _ rfl) h31
  have h33 := stepA g S a33 (nextLeaf g.mono a31 S _ rfl) h32
  have h34 := stepC g F c34 (nextLeaf g.mono c32 F _ rfl) h33
  have h35 := stepA g S a35 (nextLeaf g.mono a33 S _ rfl) h34
  have h36 := stepC g F c36 (nextLeaf g.mono c34 F _ rfl) h35
  have h37 := stepA g S a37 (nextLeaf g.mono a35 S _ rfl) h36
  have h38 := stepC g F c38 (nextLeaf g.mono c36 F _ rfl) h37
  have h39 := stepA g T a39 (nextLeaf g.mono a37 T _ rfl) h38
  exact finish g a39 b30 c38 _ (by simp [c38]) h39

end W19SingletonThree
