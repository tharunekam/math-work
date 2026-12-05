import Init.Data.Nat.Lemmas

namespace W122.DualNeighborhood

def markedAfter (a b c previous : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (x,y) :: tail =>
    decide (previous < x) && ((1+a*x)*(1+b*x)*(1+c*x) == y*y) && markedAfter a b c x tail

def four (a b c : Nat) (marks : List (Nat × Nat)) : Bool :=
  decide (0<a ∧ a<b ∧ b<c) && (marks.length == 4) && markedAfter a b c 0 marks

theorem positiveExamples :
    four 1 11 9890 [(10,10989), (48,110929), (168,720551), (898,8881221)] &&
    four 1 48 4084081 [(1,20006), (6,222649), (50,5000499), (85084,347489947805)] &&
    four 1 60 518995801 [(2,613833), (14,9573915), (70,104096579), (8649929,4489276829948130)] &&
    four 1 7 4551 [(9,5120), (120,235741), (649,2953600), (6240,87987119)] &&
    four 1 7 5062 [(2,675), (23,21276), (240,701551), (722,3654765)] &&
    four 1 78 14897611 [(8,818775), (220,111490301), (384,256846975), (190994,2845354315335)] &&
    four 1 8 5617 [(1,318), (120,279961), (701,3937518), (4095,55556864)] &&
    four 5 7 2882 [(1,372), (24,37609), (82,236325), (3432,63859225)] := by decide

#print axioms positiveExamples
end W122.DualNeighborhood
