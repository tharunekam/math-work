module
prelude
public import W868Draft.UnitPropagation

@[expose] public section

namespace W868.CoreFortyTwo

open Std.Sat W868.UnitPropagation

/- n11-1x1-2x1-3x1-4x1
DIMACS SHA-256 c88df5e035450a38f3782f3e29916676c67e9658e7e0705cd98393664badef33
LRAT SHA-256 0c06c4bc229d1635322e9f79f7e6b0c871b0c6b8fdf9b2c2e5cc3b2ce148d31a
-/

private theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause}
    (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) :
    ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem holds_nil (a : Nat → Bool) :
    ∀ d ∈ ([] : List Clause), d.eval a = true := by simp

def hints0 : List Clause := [
    [(12, true)],
    [(10, true)],
    [(10, false), (12, false), (20, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check0 : rup [(20, false)] hints0 = true := by rfl

def hints1 : List Clause := [
    [(15, true)],
    [(10, true)],
    [(10, false), (15, false), (23, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check1 : rup [(23, false)] hints1 = true := by rfl

def hints2 : List Clause := [
    [(15, true)],
    [(12, true)],
    [(12, false), (15, false), (36, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check2 : rup [(36, false)] hints2 = true := by rfl

def hints3 : List Clause := [
    [(20, false)],
    [(20, true), (21, true), (22, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check3 : rup [(21, true), (22, true)] hints3 = true := by rfl

def hints4 : List Clause := [
    [(20, false)],
    [(20, true), (28, true), (29, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check4 : rup [(28, true), (29, true)] hints4 = true := by rfl

def hints5 : List Clause := [
    [(20, false)],
    [(20, true), (27, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check5 : rup [(27, true)] hints5 = true := by rfl

def hints6 : List Clause := [
    [(23, false)],
    [(23, true), (26, true), (31, true), (32, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check6 : rup [(26, true), (31, true), (32, true)] hints6 = true := by rfl

def hints7 : List Clause := [
    [(23, false)],
    [(23, true), (31, true), (32, true), (33, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check7 : rup [(31, true), (32, true), (33, true)] hints7 = true := by rfl

def hints8 : List Clause := [
    [(23, false)],
    [(23, true), (30, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check8 : rup [(30, true)] hints8 = true := by rfl

def hints9 : List Clause := [
    [(36, false)],
    [(22, true), (29, true), (36, true), (41, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check9 : rup [(22, true), (29, true), (41, true)] hints9 = true := by rfl

def hints10 : List Clause := [
    [(36, false)],
    [(14, true), (36, true), (41, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check10 : rup [(14, true), (41, true)] hints10 = true := by rfl

def hints11 : List Clause := [
    [(23, false)],
    [(16, true), (17, true), (18, true), (23, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check11 : rup [(16, true), (17, true), (18, true)] hints11 = true := by rfl

def hints12 : List Clause := [
    [(23, false)],
    [(11, true), (23, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check12 : rup [(11, true)] hints12 = true := by rfl

def hints13 : List Clause := [
    [(36, false)],
    [(13, true), (14, true), (36, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check13 : rup [(13, true), (14, true)] hints13 = true := by rfl

def hints14 : List Clause := [
    [(20, false)],
    [(23, false)],
    [(36, false)],
    [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check14 : rup [(18, true), (31, true), (32, true)] hints14 = true := by rfl

def hints15 : List Clause := [
    [(20, false)],
    [(14, true), (20, true), (28, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check15 : rup [(14, true), (28, true)] hints15 = true := by rfl

def hints16 : List Clause := [
    [(20, false)],
    [(23, false)],
    [(36, false)],
    [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check16 : rup [(17, true), (18, true), (31, true)] hints16 = true := by rfl

def hints17 : List Clause := [
    [(16, true), (17, false)],
    [(16, true), (18, false)],
    [(16, true), (17, true), (18, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check17 : rup [(16, true)] hints17 = true := by rfl

def hints18 : List Clause := [
    [(444, false), (24, true), (25, false)],
    [(444, false), (24, false), (25, false), (445, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check18 : rup [(25, false), (444, false), (445, true)] hints18 = true := by rfl

def hints19 : List Clause := [
    [(30, true)],
    [(11, true)],
    [(15, true)],
    [(14, true), (41, true)],
    [(13, true), (14, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)],
    [(14, true), (28, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check19 : rup [(14, true)] hints19 = true := by rfl

def hints20 : List Clause := [
    [(14, true)],
    [(13, true), (14, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check20 : rup [(13, true)] hints20 = true := by rfl

def hints21 : List Clause := [
    [(13, true)],
    [(14, true)],
    [(13, false), (14, false), (437, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check21 : rup [(437, true)] hints21 = true := by rfl

def hints22 : List Clause := [
    [(450, false), (24, false), (26, false), (451, true)],
    [(450, false), (24, true), (26, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check22 : rup [(451, true), (26, false), (450, false)] hints22 = true := by rfl

def hints23 : List Clause := [
    [(16, true)],
    [(31, true), (32, true), (33, true)],
    [(26, true), (31, true), (32, true)],
    [(18, true), (31, true), (32, true)],
    [(451, false), (31, true), (33, false)],
    [(16, false), (18, false), (450, true)],
    [(451, true), (26, false), (450, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check23 : rup [(32, true), (31, true)] hints23 = true := by rfl

def hints24 : List Clause := [
    [(437, true)],
    [(437, false), (21, true), (22, false)],
    [(21, true), (22, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check24 : rup [(21, true)] hints24 = true := by rfl

def hints25 : List Clause := [
    [(12, true)],
    [(27, true)],
    [(21, true)],
    [(14, true)],
    [(16, true)],
    [(10, true)],
    [(13, true)],
    [(30, true)],
    [(11, true)],
    [(15, true)],
    [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)],
    [(37, true), (419, true)],
    [(10, false), (13, false), (16, false), (21, false), (24, false), (42, false)],
    [(42, true), (419, false), (420, true)],
    [(46, true), (420, false)],
    [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)],
    [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)],
    [(28, true), (29, true)],
    [(22, true), (29, true), (41, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check25 : rup [(24, false), (31, false)] hints25 = true := by rfl

def hints26 : List Clause := [
    [(27, true)],
    [(12, true)],
    [(13, true)],
    [(16, true)],
    [(14, true)],
    [(11, true)],
    [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)],
    [(24, false), (31, false)],
    [(24, true), (414, true)],
    [(414, false), (417, true)],
    [(37, true), (417, false), (418, true)],
    [(418, false), (420, true)],
    [(42, true), (418, false)],
    [(46, true), (420, false)],
    [(11, false), (13, false), (16, false), (28, false), (31, false), (42, false)],
    [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)],
    [(28, true), (29, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check26 : rup [(31, false)] hints26 = true := by rfl

def hints27 : List Clause := [
    [(31, false)],
    [(32, true), (31, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check27 : rup [(32, true)] hints27 = true := by rfl

def hints28 : List Clause := [
    [(32, true)],
    [(31, false)],
    [(445, false), (31, true), (32, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check28 : rup [(445, false)] hints28 = true := by rfl

def hints29 : List Clause := [
    [(31, false)],
    [(17, true), (18, false)],
    [(17, true), (18, true), (31, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check29 : rup [(17, true)] hints29 = true := by rfl

def hints30 : List Clause := [
    [(17, true)],
    [(16, true)],
    [(16, false), (17, false), (444, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check30 : rup [(444, true)] hints30 = true := by rfl

def hints31 : List Clause := [
    [(17, true)],
    [(12, true)],
    [(27, true)],
    [(11, true)],
    [(32, true)],
    [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check31 : rup [(38, false)] hints31 = true := by rfl

def hints32 : List Clause := [
    [(444, true)],
    [(445, false)],
    [(25, false), (444, false), (445, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check32 : rup [(25, false)] hints32 = true := by rfl

def hints33 : List Clause := [
    [(25, false)],
    [(25, true), (422, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check33 : rup [(422, true)] hints33 = true := by rfl

def hints34 : List Clause := [
    [(422, true)],
    [(422, false), (425, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check34 : rup [(425, true)] hints34 = true := by rfl

def hints35 : List Clause := [
    [(425, true)],
    [(38, false)],
    [(38, true), (425, false), (426, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check35 : rup [(426, true)] hints35 = true := by rfl

def hints36 : List Clause := [
    [(426, true)],
    [(426, false), (428, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check36 : rup [(428, true)] hints36 = true := by rfl

def hints37 : List Clause := [
    [(426, true)],
    [(43, true), (426, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check37 : rup [(43, true)] hints37 = true := by rfl

def hints38 : List Clause := [
    [(428, true)],
    [(47, true), (428, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check38 : rup [(47, true)] hints38 = true := by rfl

def hints39 : List Clause := [
    [(43, true)],
    [(11, true)],
    [(13, true)],
    [(32, true)],
    [(17, true)],
    [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check39 : rup [(28, false)] hints39 = true := by rfl

def hints40 : List Clause := [
    [(47, true)],
    [(11, true)],
    [(14, true)],
    [(32, true)],
    [(17, true)],
    [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check40 : rup [(29, false)] hints40 = true := by rfl

def hints41 : List Clause := [
    [(28, false)],
    [(29, false)],
    [(28, true), (29, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check41 : rup [] hints41 = true := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem no_assignment (a : Nat → Bool)
    (c724 : CNF.Clause.eval a [(24, true), (414, true)] = true)
    (c725 : CNF.Clause.eval a [(414, false), (417, true)] = true)
    (c731 : CNF.Clause.eval a [(37, true), (417, false), (418, true)] = true)
    (c732 : CNF.Clause.eval a [(418, false), (420, true)] = true)
    (c733 : CNF.Clause.eval a [(42, true), (418, false)] = true)
    (c734 : CNF.Clause.eval a [(37, true), (419, true)] = true)
    (c735 : CNF.Clause.eval a [(42, true), (419, false), (420, true)] = true)
    (c736 : CNF.Clause.eval a [(46, true), (420, false)] = true)
    (c742 : CNF.Clause.eval a [(25, true), (422, true)] = true)
    (c743 : CNF.Clause.eval a [(422, false), (425, true)] = true)
    (c749 : CNF.Clause.eval a [(38, true), (425, false), (426, true)] = true)
    (c750 : CNF.Clause.eval a [(426, false), (428, true)] = true)
    (c751 : CNF.Clause.eval a [(43, true), (426, false)] = true)
    (c754 : CNF.Clause.eval a [(47, true), (428, false)] = true)
    (c773 : CNF.Clause.eval a [(10, false), (12, false), (20, false)] = true)
    (c774 : CNF.Clause.eval a [(10, false), (15, false), (23, false)] = true)
    (c775 : CNF.Clause.eval a [(12, false), (15, false), (36, false)] = true)
    (c782 : CNF.Clause.eval a [(10, false), (13, false), (16, false), (21, false), (24, false), (42, false)] = true)
    (c786 : CNF.Clause.eval a [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)] = true)
    (c790 : CNF.Clause.eval a [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)] = true)
    (c791 : CNF.Clause.eval a [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)] = true)
    (c793 : CNF.Clause.eval a [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)] = true)
    (c794 : CNF.Clause.eval a [(11, false), (13, false), (16, false), (28, false), (31, false), (42, false)] = true)
    (c795 : CNF.Clause.eval a [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)] = true)
    (c798 : CNF.Clause.eval a [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)] = true)
    (c799 : CNF.Clause.eval a [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)] = true)
    (c801 : CNF.Clause.eval a [(13, true), (14, false)] = true)
    (c803 : CNF.Clause.eval a [(13, false), (14, false), (437, true)] = true)
    (c804 : CNF.Clause.eval a [(437, false), (21, true), (22, false)] = true)
    (c822 : CNF.Clause.eval a [(16, true), (17, false)] = true)
    (c824 : CNF.Clause.eval a [(16, false), (17, false), (444, true)] = true)
    (c825 : CNF.Clause.eval a [(444, false), (24, true), (25, false)] = true)
    (c827 : CNF.Clause.eval a [(444, false), (24, false), (25, false), (445, true)] = true)
    (c828 : CNF.Clause.eval a [(445, false), (31, true), (32, false)] = true)
    (c840 : CNF.Clause.eval a [(16, true), (18, false)] = true)
    (c842 : CNF.Clause.eval a [(16, false), (18, false), (450, true)] = true)
    (c843 : CNF.Clause.eval a [(450, false), (24, true), (26, false)] = true)
    (c845 : CNF.Clause.eval a [(450, false), (24, false), (26, false), (451, true)] = true)
    (c846 : CNF.Clause.eval a [(451, false), (31, true), (33, false)] = true)
    (c858 : CNF.Clause.eval a [(17, true), (18, false)] = true)
    (c877 : CNF.Clause.eval a [(10, true)] = true)
    (c881 : CNF.Clause.eval a [(12, true)] = true)
    (c889 : CNF.Clause.eval a [(15, true)] = true)
    (c890 : CNF.Clause.eval a [(20, true), (21, true), (22, true)] = true)
    (c896 : CNF.Clause.eval a [(20, true), (28, true), (29, true)] = true)
    (c897 : CNF.Clause.eval a [(20, true), (27, true)] = true)
    (c904 : CNF.Clause.eval a [(23, true), (26, true), (31, true), (32, true)] = true)
    (c912 : CNF.Clause.eval a [(23, true), (31, true), (32, true), (33, true)] = true)
    (c913 : CNF.Clause.eval a [(23, true), (30, true)] = true)
    (c946 : CNF.Clause.eval a [(22, true), (29, true), (36, true), (41, true)] = true)
    (c948 : CNF.Clause.eval a [(14, true), (36, true), (41, true)] = true)
    (c957 : CNF.Clause.eval a [(16, true), (17, true), (18, true), (23, true)] = true)
    (c964 : CNF.Clause.eval a [(11, true), (23, true)] = true)
    (c995 : CNF.Clause.eval a [(13, true), (14, true), (36, true)] = true)
    (c1025 : CNF.Clause.eval a [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)] = true)
    (c1030 : CNF.Clause.eval a [(14, true), (20, true), (28, true)] = true)
    (c1042 : CNF.Clause.eval a [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)] = true)
    : False := by
    have c1048 := rup_sound [(20, false)] hints0 check0 a (holds_cons a c881 (holds_cons a c877 (holds_cons a c773 (holds_nil a))))
    have c1049 := rup_sound [(23, false)] hints1 check1 a (holds_cons a c889 (holds_cons a c877 (holds_cons a c774 (holds_nil a))))
    have c1050 := rup_sound [(36, false)] hints2 check2 a (holds_cons a c889 (holds_cons a c881 (holds_cons a c775 (holds_nil a))))
    have c1051 := rup_sound [(21, true), (22, true)] hints3 check3 a (holds_cons a c1048 (holds_cons a c890 (holds_nil a)))
    have c1052 := rup_sound [(28, true), (29, true)] hints4 check4 a (holds_cons a c1048 (holds_cons a c896 (holds_nil a)))
    have c1053 := rup_sound [(27, true)] hints5 check5 a (holds_cons a c1048 (holds_cons a c897 (holds_nil a)))
    have c1054 := rup_sound [(26, true), (31, true), (32, true)] hints6 check6 a (holds_cons a c1049 (holds_cons a c904 (holds_nil a)))
    have c1055 := rup_sound [(31, true), (32, true), (33, true)] hints7 check7 a (holds_cons a c1049 (holds_cons a c912 (holds_nil a)))
    have c1056 := rup_sound [(30, true)] hints8 check8 a (holds_cons a c1049 (holds_cons a c913 (holds_nil a)))
    have c1057 := rup_sound [(22, true), (29, true), (41, true)] hints9 check9 a (holds_cons a c1050 (holds_cons a c946 (holds_nil a)))
    have c1058 := rup_sound [(14, true), (41, true)] hints10 check10 a (holds_cons a c1050 (holds_cons a c948 (holds_nil a)))
    have c1059 := rup_sound [(16, true), (17, true), (18, true)] hints11 check11 a (holds_cons a c1049 (holds_cons a c957 (holds_nil a)))
    have c1060 := rup_sound [(11, true)] hints12 check12 a (holds_cons a c1049 (holds_cons a c964 (holds_nil a)))
    have c1061 := rup_sound [(13, true), (14, true)] hints13 check13 a (holds_cons a c1050 (holds_cons a c995 (holds_nil a)))
    have c1062 := rup_sound [(18, true), (31, true), (32, true)] hints14 check14 a (holds_cons a c1048 (holds_cons a c1049 (holds_cons a c1050 (holds_cons a c1025 (holds_nil a)))))
    have c1063 := rup_sound [(14, true), (28, true)] hints15 check15 a (holds_cons a c1048 (holds_cons a c1030 (holds_nil a)))
    have c1064 := rup_sound [(17, true), (18, true), (31, true)] hints16 check16 a (holds_cons a c1048 (holds_cons a c1049 (holds_cons a c1050 (holds_cons a c1042 (holds_nil a)))))
    have c1065 := rup_sound [(16, true)] hints17 check17 a (holds_cons a c822 (holds_cons a c840 (holds_cons a c1059 (holds_nil a))))
    have c1066 := rup_sound [(25, false), (444, false), (445, true)] hints18 check18 a (holds_cons a c825 (holds_cons a c827 (holds_nil a)))
    have c1067 := rup_sound [(14, true)] hints19 check19 a (holds_cons a c1056 (holds_cons a c1060 (holds_cons a c889 (holds_cons a c1058 (holds_cons a c1061 (holds_cons a c793 (holds_cons a c1063 (holds_nil a))))))))
    have c1068 := rup_sound [(13, true)] hints20 check20 a (holds_cons a c1067 (holds_cons a c801 (holds_nil a)))
    have c1069 := rup_sound [(437, true)] hints21 check21 a (holds_cons a c1068 (holds_cons a c1067 (holds_cons a c803 (holds_nil a))))
    have c1070 := rup_sound [(451, true), (26, false), (450, false)] hints22 check22 a (holds_cons a c845 (holds_cons a c843 (holds_nil a)))
    have c1071 := rup_sound [(32, true), (31, true)] hints23 check23 a (holds_cons a c1065 (holds_cons a c1055 (holds_cons a c1054 (holds_cons a c1062 (holds_cons a c846 (holds_cons a c842 (holds_cons a c1070 (holds_nil a))))))))
    have c1072 := rup_sound [(21, true)] hints24 check24 a (holds_cons a c1069 (holds_cons a c804 (holds_cons a c1051 (holds_nil a))))
    have c1073 := rup_sound [(24, false), (31, false)] hints25 check25 a (holds_cons a c881 (holds_cons a c1053 (holds_cons a c1072 (holds_cons a c1067 (holds_cons a c1065 (holds_cons a c877 (holds_cons a c1068 (holds_cons a c1056 (holds_cons a c1060 (holds_cons a c889 (holds_cons a c790 (holds_cons a c734 (holds_cons a c782 (holds_cons a c735 (holds_cons a c736 (holds_cons a c798 (holds_cons a c786 (holds_cons a c1052 (holds_cons a c1057 (holds_cons a c793 (holds_nil a)))))))))))))))))))))
    have c1074 := rup_sound [(31, false)] hints26 check26 a (holds_cons a c1053 (holds_cons a c881 (holds_cons a c1068 (holds_cons a c1065 (holds_cons a c1067 (holds_cons a c1060 (holds_cons a c790 (holds_cons a c1073 (holds_cons a c724 (holds_cons a c725 (holds_cons a c731 (holds_cons a c732 (holds_cons a c733 (holds_cons a c736 (holds_cons a c794 (holds_cons a c798 (holds_cons a c1052 (holds_nil a))))))))))))))))))
    have c1075 := rup_sound [(32, true)] hints27 check27 a (holds_cons a c1074 (holds_cons a c1071 (holds_nil a)))
    have c1076 := rup_sound [(445, false)] hints28 check28 a (holds_cons a c1075 (holds_cons a c1074 (holds_cons a c828 (holds_nil a))))
    have c1077 := rup_sound [(17, true)] hints29 check29 a (holds_cons a c1074 (holds_cons a c858 (holds_cons a c1064 (holds_nil a))))
    have c1078 := rup_sound [(444, true)] hints30 check30 a (holds_cons a c1077 (holds_cons a c1065 (holds_cons a c824 (holds_nil a))))
    have c1079 := rup_sound [(38, false)] hints31 check31 a (holds_cons a c1077 (holds_cons a c881 (holds_cons a c1053 (holds_cons a c1060 (holds_cons a c1075 (holds_cons a c791 (holds_nil a)))))))
    have c1080 := rup_sound [(25, false)] hints32 check32 a (holds_cons a c1078 (holds_cons a c1076 (holds_cons a c1066 (holds_nil a))))
    have c1081 := rup_sound [(422, true)] hints33 check33 a (holds_cons a c1080 (holds_cons a c742 (holds_nil a)))
    have c1082 := rup_sound [(425, true)] hints34 check34 a (holds_cons a c1081 (holds_cons a c743 (holds_nil a)))
    have c1083 := rup_sound [(426, true)] hints35 check35 a (holds_cons a c1082 (holds_cons a c1079 (holds_cons a c749 (holds_nil a))))
    have c1084 := rup_sound [(428, true)] hints36 check36 a (holds_cons a c1083 (holds_cons a c750 (holds_nil a)))
    have c1085 := rup_sound [(43, true)] hints37 check37 a (holds_cons a c1083 (holds_cons a c751 (holds_nil a)))
    have c1086 := rup_sound [(47, true)] hints38 check38 a (holds_cons a c1084 (holds_cons a c754 (holds_nil a)))
    have c1087 := rup_sound [(28, false)] hints39 check39 a (holds_cons a c1085 (holds_cons a c1060 (holds_cons a c1068 (holds_cons a c1075 (holds_cons a c1077 (holds_cons a c795 (holds_nil a)))))))
    have c1088 := rup_sound [(29, false)] hints40 check40 a (holds_cons a c1086 (holds_cons a c1060 (holds_cons a c1067 (holds_cons a c1075 (holds_cons a c1077 (holds_cons a c799 (holds_nil a)))))))
    have c1089 := rup_sound [] hints41 check41 a (holds_cons a c1087 (holds_cons a c1088 (holds_cons a c1052 (holds_nil a))))
    exact Bool.false_ne_true c1089

end W868.CoreFortyTwo

#print axioms W868.CoreFortyTwo.no_assignment
