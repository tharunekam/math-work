/- SPDX-License-Identifier: Apache-2.0 -/
import W19GapSchedule
namespace W19SevenSuccessorBatch15
open W19ExactBoard W19ExactWord W19ExactChoices W19GapSchedule W19FamilyReduction
set_option maxHeartbeats 4000000
namespace p11123112122
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,2,1,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first,.both,.first] (.down .both [.second,.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.first,.both,.second] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.both])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[1,3,1,1,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123112122
namespace p11123112212
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,2,2,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.first,.first,.both,.second,.second] .stay))⟩,
    ⟨.b,.second,.fresh .second [.both] (.down .second [.second] (.down .second [.second,.second,.second] .stay))⟩,
    ⟨.c,.second,.fresh .both [] (.down .second [.second,.both,.first,.both,.first] (.down .second [.second] .stay))⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.first,.both,.first]),(.first,[.first])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[1,3,1,0,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123112212
namespace p11123112222
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,2,2,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.second] (.down .both [.first,.first,.both,.first] (.down .both [.second,.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [] (.down .both [.both,.both,.first,.both,.second] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[1,4,1,0,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123112222
namespace p11123112312
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,2,3,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.second,.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.both,[.both]),(.second,[.both,.first])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.both,[.first]),(.first,[.both,.second])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[2,1,1,0,1,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123112312
namespace p11123112322
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,2,3,2,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.second,.both,.first] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.second,.both,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first,.both]),(.second,[])]⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again [(.both,[.second])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[2,1,1,0,2,0,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123112322
namespace p11123113112
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,3,1,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.both,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.first]),(.second,[.second,.second])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[.first]),(.both,[.first,.both])]⟩,
    ⟨.c,.first,.again [(.first,[.both,.first])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[2,0,1,1,2,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123113112
namespace p11123113122
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,3,1,2,2]
def word : List Event := [
    ⟨.a,.first,.fresh .both [.both] (.down .both [.both] (.down .first [.first,.both,.both,.second,.second] .stay))⟩,
    ⟨.b,.first,.fresh .first [.both,.second] (.down .first [] (.down .first [.first] .stay))⟩,
    ⟨.a,.first,.again []⟩,
    ⟨.b,.first,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both,.first]),(.both,[.second,.both,.second])]⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.first,.again [(.both,[.first,.both,.second]),(.first,[.both,.second])]⟩,
    ⟨.a,.second,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again []⟩,
    ⟨.b,.both,.again [(.both,[])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again [(.both,[]),(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[])]⟩,
    ⟨.b,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again [(.second,[]),(.second,[.second])]⟩,
    ⟨.c,.second,.again [(.second,[])]⟩,
    ⟨.b,.second,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[2,0,1,2,1,0,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123113122
namespace p11123113212
abbrev X : List ℕ := [1,1,1,2,3,1]
abbrev Y : List ℕ := [1,3,2,1,2]
def word : List Event := [
    ⟨.a,.both,.fresh .both [.both] (.down .both [.both] (.down .both [.both,.both,.both] .stay))⟩,
    ⟨.b,.both,.fresh .both [.both] (.down .both [.second] (.down .both [.both,.second,.second] .stay))⟩,
    ⟨.c,.both,.fresh .both [.both] (.down .both [] (.down .both [.both] .stay))⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both,.both,.first]),(.second,[])]⟩,
    ⟨.b,.second,.again []⟩,
    ⟨.c,.second,.again [(.second,[.both])]⟩,
    ⟨.b,.second,.again [(.second,[])]⟩,
    ⟨.c,.both,.again []⟩,
    ⟨.b,.first,.again [(.first,[.both,.first]),(.first,[])]⟩,
    ⟨.a,.both,.again []⟩,
    ⟨.b,.both,.again [(.both,[.both])]⟩,
    ⟨.c,.both,.again [(.both,[.first])]⟩,
    ⟨.a,.both,.again [(.both,[])]⟩,
    ⟨.b,.both,.again []⟩,
    ⟨.c,.first,.again []⟩,
    ⟨.a,.second,.again [(.both,[]),(.second,[.both,.first])]⟩,
    ⟨.c,.first,.again [(.first,[])]⟩,
    ⟨.a,.both,.again []⟩]
theorem records : architectRecord (true,X)=[2,1,3,0,0,1] ∧ architectRecord (true,Y)=[2,0,1,2,0,1,0] := ⟨rfl,rfl⟩
theorem checked : accepts (architectRecord (true,X)) (architectRecord (true,Y)) word=true := rfl
theorem triangle (g : Family) (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y)) (floor : ℕ) (win : RootWin g.f g.pay floor) :
    ExactTriangle g := certificate g word (by rw [hl,hr];exact checked) floor win
end p11123113212
end W19SevenSuccessorBatch15
