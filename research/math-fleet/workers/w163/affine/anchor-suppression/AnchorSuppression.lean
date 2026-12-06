namespace W163AnchorSuppression
def bx (a b : Bool) : Bool := if a then !b else b
def tri (a b c : Bool) : Bool := bx (bx a b) c

theorem cross_cancel (u c : Bool) : tri u c c = u := by
  cases u <;> cases c <;> decide

theorem opposite_triangles (u c : Bool) :
    tri (!u) c c != tri u c c := by
  cases u <;> cases c <;> decide

theorem complement_three (a b c : Bool) :
    tri (!a) (!b) (!c) = !(tri a b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem zero_star (a : Bool) : tri false false a = a := by
  cases a <;> decide

theorem three_faces_force_four (a b c d e f t : Bool) :
    tri a b d = t → tri a c e = t → tri b c f = t →
    tri d e f = t := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases t <;> decide

#print axioms cross_cancel
#print axioms opposite_triangles
#print axioms complement_three
#print axioms zero_star
#print axioms three_faces_force_four
end W163AnchorSuppression
