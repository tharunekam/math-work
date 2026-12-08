import SeventeenSelection
import SeventeenChecks0
import SeventeenChecks1
import SeventeenChecks2
import SeventeenChecks3
namespace PentominoSeventeen.Local

def fixed (side k : Nat) : Shape :=
  ⟨if side<2 then 7 else 8,if side=0 ∨ side=3 then 7 else 8,k,
    by split <;> decide,by split <;> decide⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fixed_facts (s k : Fin 4) : Facts (fixed s.val k.val) := by
  fin_cases s <;> fin_cases k <;> constructor <;> decide +kernel

set_option maxHeartbeats 0 in
theorem optional_four : ∀ s : Fin 4, (Box.optional (fixed s.val 0).a (fixed s.val 0).b).length=4 := by
  decide +kernel

theorem fixed_check (s k : Fin 4) : Automatic.verify s.val (fixed s.val k.val).a (fixed s.val k.val).b k.val=true := by
  fin_cases s <;> fin_cases k <;> first
  | exact Automatic.verified_0_0
  | exact Automatic.verified_0_1
  | exact Automatic.verified_0_2
  | exact Automatic.verified_0_3
  | exact Automatic.verified_1_0
  | exact Automatic.verified_1_1
  | exact Automatic.verified_1_2
  | exact Automatic.verified_1_3
  | exact Automatic.verified_2_0
  | exact Automatic.verified_2_1
  | exact Automatic.verified_2_2
  | exact Automatic.verified_2_3
  | exact Automatic.verified_3_0
  | exact Automatic.verified_3_1
  | exact Automatic.verified_3_2
  | exact Automatic.verified_3_3

theorem all_counts {side k full : Nat} (kind : side<4) (D : Data (fixed side k) full)
    (core : ∀ p<area (fixed side k), p/((fixed side k).b+2)<(fixed side k).a →
      p%((fixed side k).b+2)<(fixed side k).b → full.testBit p=true) :
    condition side k (Box.horizontal (fixed side k).a (fixed side k).b full)
      (Box.vertical (fixed side k).a (fixed side k).b full)=true := by
  by_cases low : k<4
  · let S := fixed side k
    have fs := fixed_facts ⟨side,kind⟩ ⟨k,low⟩
    have model := selection fs D core
    have extra : (Box.optional S.a S.b).length=4 := optional_four ⟨side,kind⟩
    have transfer (p : Nat) (needed : (Box.required S.a S.b k).testBit p=true) :
        ∃ q∈Automatic.ways S.a S.b k p, model.chosen q ∧ q.testBit p=true := by
      obtain ⟨q,can,selected,hit⟩ := model.covers p needed
      have bound : p<area S+k+4 := bit_bound fs.top needed
      have realBound : p<Box.size S.a S.b k := by simpa only [Box.size,extra,area] using bound
      exact ⟨q,Automatic.ways_member realBound needed can hit,selected,hit⟩
    have result := Automatic.sound (Box.required S.a S.b k) (Automatic.points S.a S.b k)
      (Automatic.ways S.a S.b k) (Automatic.verdict side S.a S.b k) model.chosen (foot D) 45
      model.footprint transfer model.touches model.separate (fixed_check ⟨side,kind⟩ ⟨k,low⟩)
    have edges := Edges.projected (a:=S.a) (b:=S.b) (by have h:=S.rows; omega)
      (by have h:=S.columns; omega) (fun _ h=>foot_bit fs D h)
    change condition side k (Box.horizontal S.a S.b (foot D)) (Box.vertical S.a S.b (foot D))=true at result
    rwa [edges.1,edges.2] at result
  · exact high_condition (by omega)

end PentominoSeventeen.Local
#print axioms PentominoSeventeen.Local.all_counts
