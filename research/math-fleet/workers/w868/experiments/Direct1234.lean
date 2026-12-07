module
prelude
public import W868Draft.UnitPropagation

@[expose] public section

namespace W868.Direct1234

open Std.Sat W868.UnitPropagation

/- Case n11-1x1-2x1-3x1-4x1. DIMACS SHA-256 9aaa0b9a0c6c0f76027494afe6f00eee89a06f3d0859e1ffb5b4beba53043a10. LRAT SHA-256 ac4e48e1e99a66a608caa6f1dd241eb224c05aa8fd3c572863ed6742d0b5145d. -/

private theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause}
    (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) :
    ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem holds_nil (a : Nat → Bool) :
    ∀ d ∈ ([] : List Clause), d.eval a = true := by simp

def hints0 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(20, true), (28, true), (29, true)],
    [(20, true), (27, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(11, false), (12, false), (18, false), (27, false), (33, false), (39, false)],
    [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)],
    [(11, false), (14, false), (18, false), (29, false), (33, false), (48, false)],
    [(21, true), (28, true), (36, true), (45, true)],
    [(39, true), (44, true), (48, true)],
    [(10, false), (13, false), (18, false), (21, false), (26, false), (44, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check0 : rup [(33, false), (13, false), (18, false), (14, false), (26, false), (28, true)] hints0 = true := by rfl

def hints1 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(20, true), (27, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(11, false), (12, false), (18, false), (27, false), (33, false), (39, false)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)],
    [(11, false), (13, false), (18, false), (28, false), (33, false), (44, false)],
    [(23, true), (36, true), (41, true), (45, true)],
    [(39, true), (44, true), (48, true)],
    [(10, false), (14, false), (18, false), (22, false), (26, false), (48, false)],
    [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)],
    [(22, true), (29, true), (36, true), (41, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check1 : rup [(33, false), (13, false), (18, false), (14, false), (26, false), (28, false)] hints1 = true := by rfl

def hints2 : List Clause := [
    [(33, false), (13, false), (18, false), (14, false), (26, false), (28, true)],
    [(33, false), (13, false), (18, false), (14, false), (26, false), (28, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check2 : rup [(33, false), (13, false), (18, false), (14, false), (26, false)] hints2 = true := by rfl

def hints3 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(20, true), (27, true)],
    [(11, true), (23, true)],
    [(11, false), (12, false), (18, false), (27, false), (33, false), (39, false)],
    [(26, true), (39, true), (44, true)],
    [(26, true), (39, true), (48, true)],
    [(11, false), (13, false), (18, false), (28, false), (33, false), (44, false)],
    [(11, false), (14, false), (18, false), (29, false), (33, false), (48, false)],
    [(20, true), (28, true), (29, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check3 : rup [(33, false), (13, false), (18, false), (14, false), (26, true)] hints3 = true := by rfl

def hints4 : List Clause := [
    [(33, false), (13, false), (18, false), (14, false), (26, false)],
    [(33, false), (13, false), (18, false), (14, false), (26, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check4 : rup [(33, false), (13, false), (18, false), (14, false)] hints4 = true := by rfl

def hints5 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(23, true), (30, true)],
    [(14, true), (36, true), (41, true)],
    [(11, true), (23, true)],
    [(14, true), (20, true), (28, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check5 : rup [(13, false), (14, true)] hints5 = true := by rfl

def hints6 : List Clause := [
    [(33, false), (13, false), (18, false), (14, false)],
    [(13, false), (14, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check6 : rup [(33, false), (13, false), (18, false)] hints6 = true := by rfl

def hints7 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, false), (14, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(20, true), (27, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)],
    [(11, false), (13, false), (16, false), (28, false), (31, false), (42, false)],
    [(20, true), (28, true), (29, true)],
    [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)],
    [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)],
    [(21, true), (28, true), (36, true), (45, true)],
    [(24, true), (37, true), (46, true)],
    [(10, false), (13, false), (16, false), (21, false), (24, false), (42, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check7 : rup [(42, false), (13, false), (16, false), (31, false)] hints7 = true := by rfl

def hints8 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, false), (14, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(20, true), (27, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)],
    [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)],
    [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)],
    [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)],
    [(20, true), (28, true), (29, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)],
    [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)],
    [(22, true), (29, true), (36, true), (41, true)],
    [(25, true), (38, true), (43, true)],
    [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check8 : rup [(47, false), (13, false), (18, true), (31, true)] hints8 = true := by rfl

def hints9 : List Clause := [
    [(42, false), (13, false), (16, false), (31, false)],
    [(47, false), (13, false), (18, true), (31, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check9 : rup [(42, false), (47, false), (13, false), (18, true), (16, false)] hints9 = true := by rfl

def hints10 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, false), (14, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(20, true), (27, true)],
    [(23, true), (30, true)],
    [(16, true), (17, true), (18, true), (23, true)],
    [(11, true), (23, true)],
    [(16, true), (18, true), (20, true), (23, true), (32, true), (36, true)],
    [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)],
    [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)],
    [(20, true), (28, true), (29, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)],
    [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)],
    [(22, true), (29, true), (36, true), (41, true)],
    [(25, true), (38, true), (43, true)],
    [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check10 : rup [(47, false), (13, false), (18, true), (16, true)] hints10 = true := by rfl

def hints11 : List Clause := [
    [(42, false), (47, false), (13, false), (18, true), (16, false)],
    [(47, false), (13, false), (18, true), (16, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check11 : rup [(42, false), (47, false), (13, false), (18, true)] hints11 = true := by rfl

def hints12 : List Clause := [
    [(33, false), (13, false), (18, false)],
    [(42, false), (47, false), (13, false), (18, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check12 : rup [(42, false), (47, false), (33, false), (13, false)] hints12 = true := by rfl

def hints13 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(13, true), (14, true), (36, true)],
    [(13, true), (36, true), (45, true)],
    [(13, true), (20, true), (29, true)],
    [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check13 : rup [(13, true)] hints13 = true := by rfl

def hints14 : List Clause := [
    [(42, false), (47, false), (33, false), (13, false)],
    [(13, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check14 : rup [(42, false), (47, false), (33, false)] hints14 = true := by rfl

def hints15 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(20, true), (27, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(13, false), (14, true)],
    [(42, false), (13, false), (16, false), (31, false)],
    [(16, true), (17, true), (20, true), (23, true), (33, true), (36, true)],
    [(16, true), (20, true), (23, true), (32, true), (33, true), (36, true)],
    [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)],
    [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)],
    [(20, true), (28, true), (29, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)],
    [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)],
    [(22, true), (29, true), (36, true), (41, true)],
    [(25, true), (38, true), (43, true)],
    [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check15 : rup [(42, false), (47, false), (33, true), (31, false)] hints15 = true := by rfl

def hints16 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(23, true), (31, true), (32, true), (33, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(23, true), (25, true), (31, true), (33, true)],
    [(17, true), (20, true), (23, true), (31, true), (33, true), (36, true)],
    [(13, false), (14, true)],
    [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)],
    [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)],
    [(20, true), (28, true), (29, true)],
    [(22, true), (29, true), (36, true), (41, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check16 : rup [(47, false), (33, true), (31, true)] hints16 = true := by rfl

def hints17 : List Clause := [
    [(42, false), (47, false), (33, true), (31, false)],
    [(47, false), (33, true), (31, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check17 : rup [(42, false), (47, false), (33, true)] hints17 = true := by rfl

def hints18 : List Clause := [
    [(42, false), (47, false), (33, false)],
    [(42, false), (47, false), (33, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check18 : rup [(42, false), (47, false)] hints18 = true := by rfl

def hints19 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(20, true), (27, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(13, false), (14, true)],
    [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)],
    [(25, true), (38, true), (47, true)],
    [(38, true), (43, true), (47, true)],
    [(10, false), (13, false), (17, false), (21, false), (25, false), (43, false)],
    [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)],
    [(20, true), (28, true), (29, true)],
    [(21, true), (28, true), (36, true), (45, true)],
    [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check19 : rup [(47, true), (32, false), (17, false)] hints19 = true := by rfl

def hints20 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(33, false), (13, false), (18, false)],
    [(16, true), (17, true), (18, true), (23, true)],
    [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)],
    [(42, false), (13, false), (16, false), (31, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check20 : rup [(42, false), (33, false), (17, true)] hints20 = true := by rfl

def hints21 : List Clause := [
    [(47, true), (32, false), (17, false)],
    [(42, false), (33, false), (17, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check21 : rup [(42, false), (47, true), (33, false), (32, false)] hints21 = true := by rfl

def hints22 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(33, false), (13, false), (18, false)],
    [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)],
    [(16, true), (18, true), (20, true), (23, true), (32, true), (36, true)],
    [(42, false), (13, false), (16, false), (31, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check22 : rup [(42, false), (33, false), (32, true)] hints22 = true := by rfl

def hints23 : List Clause := [
    [(42, false), (47, true), (33, false), (32, false)],
    [(42, false), (33, false), (32, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check23 : rup [(42, false), (47, true), (33, false)] hints23 = true := by rfl

def hints24 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(47, true), (32, false), (17, false)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(17, true), (20, true), (23, true), (31, true), (33, true), (36, true)],
    [(16, true), (17, true), (20, true), (23, true), (33, true), (36, true)],
    [(42, false), (13, false), (16, false), (31, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check24 : rup [(42, false), (47, true), (33, true), (32, false)] hints24 = true := by rfl

def hints25 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(23, true), (31, true), (32, true), (33, true)],
    [(16, true), (20, true), (23, true), (32, true), (33, true), (36, true)],
    [(42, false), (13, false), (16, false), (31, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check25 : rup [(42, false), (33, true), (32, true)] hints25 = true := by rfl

def hints26 : List Clause := [
    [(42, false), (47, true), (33, true), (32, false)],
    [(42, false), (33, true), (32, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check26 : rup [(42, false), (47, true), (33, true)] hints26 = true := by rfl

def hints27 : List Clause := [
    [(42, false), (47, true), (33, false)],
    [(42, false), (47, true), (33, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check27 : rup [(42, false), (47, true)] hints27 = true := by rfl

def hints28 : List Clause := [
    [(42, false), (47, false)],
    [(42, false), (47, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check28 : rup [(42, false)] hints28 = true := by rfl

def hints29 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(20, true), (27, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(13, false), (14, true)],
    [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)],
    [(24, true), (37, true), (42, true)],
    [(37, true), (42, true), (46, true)],
    [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)],
    [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)],
    [(20, true), (28, true), (29, true)],
    [(22, true), (29, true), (36, true), (41, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check29 : rup [(42, true), (31, false), (16, false)] hints29 = true := by rfl

def hints30 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(33, false), (13, false), (18, false)],
    [(47, false), (13, false), (18, true), (16, true)],
    [(16, true), (17, true), (18, true), (23, true)],
    [(16, true), (18, true), (20, true), (23, true), (32, true), (36, true)],
    [(47, true), (32, false), (17, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check30 : rup [(33, false), (16, true)] hints30 = true := by rfl

def hints31 : List Clause := [
    [(42, true), (31, false), (16, false)],
    [(33, false), (16, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check31 : rup [(42, true), (33, false), (31, false)] hints31 = true := by rfl

def hints32 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(33, false), (13, false), (18, false)],
    [(47, false), (13, false), (18, true), (31, true)],
    [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)],
    [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)],
    [(47, true), (32, false), (17, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check32 : rup [(33, false), (31, true)] hints32 = true := by rfl

def hints33 : List Clause := [
    [(42, true), (33, false), (31, false)],
    [(33, false), (31, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check33 : rup [(42, true), (33, false)] hints33 = true := by rfl

def hints34 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(13, true)],
    [(42, true), (31, false), (16, false)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(20, true), (27, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(16, true), (17, true), (20, true), (23, true), (33, true), (36, true)],
    [(16, true), (20, true), (23, true), (32, true), (33, true), (36, true)],
    [(13, false), (14, true)],
    [(47, true), (32, false), (17, false)],
    [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)],
    [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)],
    [(20, true), (28, true), (29, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)],
    [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)],
    [(22, true), (29, true), (36, true), (41, true)],
    [(25, true), (38, true), (43, true)],
    [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check34 : rup [(42, true), (33, true), (31, false)] hints34 = true := by rfl

def hints35 : List Clause := [
    [(10, true)],
    [(12, true)],
    [(15, true)],
    [(47, false), (33, true), (31, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, false), (15, false), (36, false)],
    [(23, true), (31, true), (32, true), (33, true)],
    [(17, true), (20, true), (23, true), (31, true), (33, true), (36, true)],
    [(47, true), (32, false), (17, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check35 : rup [(33, true), (31, true)] hints35 = true := by rfl

def hints36 : List Clause := [
    [(42, true), (33, true), (31, false)],
    [(33, true), (31, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check36 : rup [(42, true), (33, true)] hints36 = true := by rfl

def hints37 : List Clause := [
    [(42, true), (33, false)],
    [(42, true), (33, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check37 : rup [(42, true)] hints37 = true := by rfl

def hints38 : List Clause := [
    [(42, false)],
    [(42, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check38 : rup [] hints38 = true := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem no_assignment (a : Nat → Bool)
    (c224 : CNF.Clause.eval a [(23, true), (36, true), (41, true), (45, true)] = true)
    (c239 : CNF.Clause.eval a [(24, true), (37, true), (42, true)] = true)
    (c240 : CNF.Clause.eval a [(24, true), (37, true), (46, true)] = true)
    (c245 : CNF.Clause.eval a [(37, true), (42, true), (46, true)] = true)
    (c259 : CNF.Clause.eval a [(25, true), (38, true), (43, true)] = true)
    (c260 : CNF.Clause.eval a [(25, true), (38, true), (47, true)] = true)
    (c265 : CNF.Clause.eval a [(38, true), (43, true), (47, true)] = true)
    (c279 : CNF.Clause.eval a [(26, true), (39, true), (44, true)] = true)
    (c280 : CNF.Clause.eval a [(26, true), (39, true), (48, true)] = true)
    (c285 : CNF.Clause.eval a [(39, true), (44, true), (48, true)] = true)
    (c286 : CNF.Clause.eval a [(10, false), (12, false), (20, false)] = true)
    (c287 : CNF.Clause.eval a [(10, false), (15, false), (23, false)] = true)
    (c288 : CNF.Clause.eval a [(12, false), (15, false), (36, false)] = true)
    (c295 : CNF.Clause.eval a [(10, false), (13, false), (16, false), (21, false), (24, false), (42, false)] = true)
    (c296 : CNF.Clause.eval a [(10, false), (13, false), (17, false), (21, false), (25, false), (43, false)] = true)
    (c297 : CNF.Clause.eval a [(10, false), (13, false), (18, false), (21, false), (26, false), (44, false)] = true)
    (c299 : CNF.Clause.eval a [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)] = true)
    (c300 : CNF.Clause.eval a [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)] = true)
    (c301 : CNF.Clause.eval a [(10, false), (14, false), (18, false), (22, false), (26, false), (48, false)] = true)
    (c303 : CNF.Clause.eval a [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)] = true)
    (c304 : CNF.Clause.eval a [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)] = true)
    (c305 : CNF.Clause.eval a [(11, false), (12, false), (18, false), (27, false), (33, false), (39, false)] = true)
    (c306 : CNF.Clause.eval a [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)] = true)
    (c307 : CNF.Clause.eval a [(11, false), (13, false), (16, false), (28, false), (31, false), (42, false)] = true)
    (c308 : CNF.Clause.eval a [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)] = true)
    (c309 : CNF.Clause.eval a [(11, false), (13, false), (18, false), (28, false), (33, false), (44, false)] = true)
    (c310 : CNF.Clause.eval a [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)] = true)
    (c311 : CNF.Clause.eval a [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)] = true)
    (c312 : CNF.Clause.eval a [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)] = true)
    (c313 : CNF.Clause.eval a [(11, false), (14, false), (18, false), (29, false), (33, false), (48, false)] = true)
    (c314 : CNF.Clause.eval a [(10, true)] = true)
    (c315 : CNF.Clause.eval a [(12, true)] = true)
    (c316 : CNF.Clause.eval a [(15, true)] = true)
    (c318 : CNF.Clause.eval a [(20, true), (28, true), (29, true)] = true)
    (c319 : CNF.Clause.eval a [(20, true), (27, true)] = true)
    (c321 : CNF.Clause.eval a [(23, true), (31, true), (32, true), (33, true)] = true)
    (c322 : CNF.Clause.eval a [(23, true), (30, true)] = true)
    (c323 : CNF.Clause.eval a [(22, true), (29, true), (36, true), (41, true)] = true)
    (c324 : CNF.Clause.eval a [(14, true), (36, true), (41, true)] = true)
    (c325 : CNF.Clause.eval a [(16, true), (17, true), (18, true), (23, true)] = true)
    (c326 : CNF.Clause.eval a [(11, true), (23, true)] = true)
    (c327 : CNF.Clause.eval a [(13, true), (14, true), (36, true)] = true)
    (c328 : CNF.Clause.eval a [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)] = true)
    (c329 : CNF.Clause.eval a [(14, true), (20, true), (28, true)] = true)
    (c330 : CNF.Clause.eval a [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)] = true)
    (c331 : CNF.Clause.eval a [(23, true), (25, true), (31, true), (33, true)] = true)
    (c332 : CNF.Clause.eval a [(17, true), (20, true), (23, true), (31, true), (33, true), (36, true)] = true)
    (c333 : CNF.Clause.eval a [(16, true), (18, true), (20, true), (23, true), (32, true), (36, true)] = true)
    (c334 : CNF.Clause.eval a [(16, true), (17, true), (20, true), (23, true), (33, true), (36, true)] = true)
    (c336 : CNF.Clause.eval a [(16, true), (20, true), (23, true), (32, true), (33, true), (36, true)] = true)
    (c337 : CNF.Clause.eval a [(21, true), (28, true), (36, true), (45, true)] = true)
    (c338 : CNF.Clause.eval a [(13, true), (36, true), (45, true)] = true)
    (c339 : CNF.Clause.eval a [(13, true), (20, true), (29, true)] = true)
    : False := by
    have c340 := rup_sound [(33, false), (13, false), (18, false), (14, false), (26, false), (28, true)] hints0 check0 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c318 (holds_cons a c319 (holds_cons a c322 (holds_cons a c326 (holds_cons a c305 (holds_cons a c310 (holds_cons a c313 (holds_cons a c337 (holds_cons a c285 (holds_cons a c297 (holds_nil a)))))))))))))))))
    have c341 := rup_sound [(33, false), (13, false), (18, false), (14, false), (26, false), (28, false)] hints1 check1 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c319 (holds_cons a c322 (holds_cons a c326 (holds_cons a c305 (holds_cons a c306 (holds_cons a c309 (holds_cons a c224 (holds_cons a c285 (holds_cons a c301 (holds_cons a c310 (holds_cons a c323 (holds_nil a))))))))))))))))))
    have c342 := rup_sound [(33, false), (13, false), (18, false), (14, false), (26, false)] hints2 check2 a (holds_cons a c340 (holds_cons a c341 (holds_nil a)))
    have c343 := rup_sound [(33, false), (13, false), (18, false), (14, false), (26, true)] hints3 check3 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c286 (holds_cons a c287 (holds_cons a c319 (holds_cons a c326 (holds_cons a c305 (holds_cons a c279 (holds_cons a c280 (holds_cons a c309 (holds_cons a c313 (holds_cons a c318 (holds_nil a))))))))))))))
    have c344 := rup_sound [(33, false), (13, false), (18, false), (14, false)] hints4 check4 a (holds_cons a c342 (holds_cons a c343 (holds_nil a)))
    have c345 := rup_sound [(13, false), (14, true)] hints5 check5 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c322 (holds_cons a c324 (holds_cons a c326 (holds_cons a c329 (holds_cons a c306 (holds_nil a))))))))))))
    have c346 := rup_sound [(33, false), (13, false), (18, false)] hints6 check6 a (holds_cons a c344 (holds_cons a c345 (holds_nil a)))
    have c347 := rup_sound [(42, false), (13, false), (16, false), (31, false)] hints7 check7 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c345 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c319 (holds_cons a c322 (holds_cons a c326 (holds_cons a c303 (holds_cons a c307 (holds_cons a c318 (holds_cons a c310 (holds_cons a c311 (holds_cons a c337 (holds_cons a c240 (holds_cons a c295 (holds_nil a)))))))))))))))))))
    have c348 := rup_sound [(47, false), (13, false), (18, true), (31, true)] hints8 check8 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c345 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c319 (holds_cons a c322 (holds_cons a c326 (holds_cons a c328 (holds_cons a c330 (holds_cons a c304 (holds_cons a c312 (holds_cons a c318 (holds_cons a c306 (holds_cons a c308 (holds_cons a c323 (holds_cons a c259 (holds_cons a c300 (holds_nil a)))))))))))))))))))))
    have c349 := rup_sound [(42, false), (47, false), (13, false), (18, true), (16, false)] hints9 check9 a (holds_cons a c347 (holds_cons a c348 (holds_nil a)))
    have c350 := rup_sound [(47, false), (13, false), (18, true), (16, true)] hints10 check10 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c345 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c319 (holds_cons a c322 (holds_cons a c325 (holds_cons a c326 (holds_cons a c333 (holds_cons a c304 (holds_cons a c312 (holds_cons a c318 (holds_cons a c306 (holds_cons a c308 (holds_cons a c323 (holds_cons a c259 (holds_cons a c300 (holds_nil a)))))))))))))))))))))
    have c351 := rup_sound [(42, false), (47, false), (13, false), (18, true)] hints11 check11 a (holds_cons a c349 (holds_cons a c350 (holds_nil a)))
    have c352 := rup_sound [(42, false), (47, false), (33, false), (13, false)] hints12 check12 a (holds_cons a c346 (holds_cons a c351 (holds_nil a)))
    have c353 := rup_sound [(13, true)] hints13 check13 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c322 (holds_cons a c326 (holds_cons a c327 (holds_cons a c338 (holds_cons a c339 (holds_cons a c310 (holds_nil a)))))))))))))
    have c354 := rup_sound [(42, false), (47, false), (33, false)] hints14 check14 a (holds_cons a c352 (holds_cons a c353 (holds_nil a)))
    have c355 := rup_sound [(42, false), (47, false), (33, true), (31, false)] hints15 check15 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c319 (holds_cons a c322 (holds_cons a c326 (holds_cons a c345 (holds_cons a c347 (holds_cons a c334 (holds_cons a c336 (holds_cons a c304 (holds_cons a c312 (holds_cons a c318 (holds_cons a c306 (holds_cons a c308 (holds_cons a c323 (holds_cons a c259 (holds_cons a c300 (holds_nil a)))))))))))))))))))))))
    have c356 := rup_sound [(47, false), (33, true), (31, true)] hints16 check16 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c321 (holds_cons a c322 (holds_cons a c326 (holds_cons a c331 (holds_cons a c332 (holds_cons a c345 (holds_cons a c300 (holds_cons a c312 (holds_cons a c318 (holds_cons a c323 (holds_cons a c306 (holds_nil a)))))))))))))))))))
    have c357 := rup_sound [(42, false), (47, false), (33, true)] hints17 check17 a (holds_cons a c355 (holds_cons a c356 (holds_nil a)))
    have c358 := rup_sound [(42, false), (47, false)] hints18 check18 a (holds_cons a c354 (holds_cons a c357 (holds_nil a)))
    have c359 := rup_sound [(47, true), (32, false), (17, false)] hints19 check19 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c319 (holds_cons a c322 (holds_cons a c326 (holds_cons a c345 (holds_cons a c304 (holds_cons a c260 (holds_cons a c265 (holds_cons a c296 (holds_cons a c308 (holds_cons a c318 (holds_cons a c337 (holds_cons a c310 (holds_nil a))))))))))))))))))))
    have c360 := rup_sound [(42, false), (33, false), (17, true)] hints20 check20 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c346 (holds_cons a c325 (holds_cons a c330 (holds_cons a c347 (holds_nil a))))))))))))
    have c361 := rup_sound [(42, false), (47, true), (33, false), (32, false)] hints21 check21 a (holds_cons a c359 (holds_cons a c360 (holds_nil a)))
    have c362 := rup_sound [(42, false), (33, false), (32, true)] hints22 check22 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c346 (holds_cons a c328 (holds_cons a c333 (holds_cons a c347 (holds_nil a))))))))))))
    have c363 := rup_sound [(42, false), (47, true), (33, false)] hints23 check23 a (holds_cons a c361 (holds_cons a c362 (holds_nil a)))
    have c364 := rup_sound [(42, false), (47, true), (33, true), (32, false)] hints24 check24 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c359 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c332 (holds_cons a c334 (holds_cons a c347 (holds_nil a))))))))))))
    have c365 := rup_sound [(42, false), (33, true), (32, true)] hints25 check25 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c321 (holds_cons a c336 (holds_cons a c347 (holds_nil a)))))))))))
    have c366 := rup_sound [(42, false), (47, true), (33, true)] hints26 check26 a (holds_cons a c364 (holds_cons a c365 (holds_nil a)))
    have c367 := rup_sound [(42, false), (47, true)] hints27 check27 a (holds_cons a c363 (holds_cons a c366 (holds_nil a)))
    have c368 := rup_sound [(42, false)] hints28 check28 a (holds_cons a c358 (holds_cons a c367 (holds_nil a)))
    have c369 := rup_sound [(42, true), (31, false), (16, false)] hints29 check29 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c319 (holds_cons a c322 (holds_cons a c326 (holds_cons a c345 (holds_cons a c303 (holds_cons a c239 (holds_cons a c245 (holds_cons a c299 (holds_cons a c311 (holds_cons a c318 (holds_cons a c323 (holds_cons a c306 (holds_nil a))))))))))))))))))))
    have c370 := rup_sound [(33, false), (16, true)] hints30 check30 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c346 (holds_cons a c350 (holds_cons a c325 (holds_cons a c333 (holds_cons a c359 (holds_nil a)))))))))))))
    have c371 := rup_sound [(42, true), (33, false), (31, false)] hints31 check31 a (holds_cons a c369 (holds_cons a c370 (holds_nil a)))
    have c372 := rup_sound [(33, false), (31, true)] hints32 check32 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c346 (holds_cons a c348 (holds_cons a c328 (holds_cons a c330 (holds_cons a c359 (holds_nil a)))))))))))))
    have c373 := rup_sound [(42, true), (33, false)] hints33 check33 a (holds_cons a c371 (holds_cons a c372 (holds_nil a)))
    have c374 := rup_sound [(42, true), (33, true), (31, false)] hints34 check34 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c353 (holds_cons a c369 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c319 (holds_cons a c322 (holds_cons a c326 (holds_cons a c334 (holds_cons a c336 (holds_cons a c345 (holds_cons a c359 (holds_cons a c304 (holds_cons a c312 (holds_cons a c318 (holds_cons a c306 (holds_cons a c308 (holds_cons a c323 (holds_cons a c259 (holds_cons a c300 (holds_nil a))))))))))))))))))))))))
    have c375 := rup_sound [(33, true), (31, true)] hints35 check35 a (holds_cons a c314 (holds_cons a c315 (holds_cons a c316 (holds_cons a c356 (holds_cons a c286 (holds_cons a c287 (holds_cons a c288 (holds_cons a c321 (holds_cons a c332 (holds_cons a c359 (holds_nil a)))))))))))
    have c376 := rup_sound [(42, true), (33, true)] hints36 check36 a (holds_cons a c374 (holds_cons a c375 (holds_nil a)))
    have c377 := rup_sound [(42, true)] hints37 check37 a (holds_cons a c373 (holds_cons a c376 (holds_nil a)))
    have c378 := rup_sound [] hints38 check38 a (holds_cons a c368 (holds_cons a c377 (holds_nil a)))
    exact Bool.false_ne_true c378

end W868.Direct1234

#print axioms W868.Direct1234.no_assignment
