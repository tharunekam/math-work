module
prelude
public import W868Draft.UnitPropagation

@[expose] public section

namespace W868.DirectN111x12x13x24x1

open Std.Sat W868.UnitPropagation

/- Case n11-1x1-2x1-3x2-4x1. DIMACS SHA-256 96ed69c3ee60eb95cef4db603c60f3372f235d9e6cda1da71035f091007d0ae7. LRAT SHA-256 6b1effb9ab5cbe3b3ba665f1a3f623b0b6fcf4f654bf341ad24ed2854e95c980. -/

private theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause}
    (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) :
    ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem holds_nil (a : Nat → Bool) :
    ∀ d ∈ ([] : List Clause), d.eval a = true := by simp

def hints0 : List Clause := [
    [(10, true)],
    [(15, true)],
    [(10, false), (13, false), (21, false)],
    [(10, false), (15, false), (23, false)],
    [(12, true), (13, true)],
    [(11, true), (23, true)],
    [(10, false), (12, false), (20, false)],
    [(13, true), (20, true), (22, true)],
    [(13, true), (20, true), (27, true)],
    [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)],
    [(25, true), (32, true)],
    [(32, true), (47, true)],
    [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check0 : rup [(14, false), (21, false), (38, false), (17, false)] hints0 = true := by rfl

def hints1 : List Clause := [
    [(10, true)],
    [(15, true), (17, true)],
    [(10, false), (13, false), (21, false)],
    [(10, false), (15, false), (23, false)],
    [(12, true), (13, true)],
    [(11, true), (23, true)],
    [(10, false), (12, false), (20, false)],
    [(13, true), (20, true), (22, true)],
    [(13, true), (20, true), (27, true)],
    [(10, false), (14, false), (18, false), (22, false), (26, false), (48, false)],
    [(26, true), (33, true)],
    [(26, true), (39, true)],
    [(11, false), (12, false), (18, false), (27, false), (33, false), (39, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check1 : rup [(14, false), (21, false), (48, false), (17, true), (18, false)] hints1 = true := by rfl

def hints2 : List Clause := [
    [(10, true)],
    [(15, true), (17, true), (18, true)],
    [(10, false), (13, false), (21, false)],
    [(10, false), (15, false), (23, false)],
    [(12, true), (13, true)],
    [(11, true), (23, true)],
    [(16, true), (17, true), (18, true), (23, true)],
    [(10, false), (12, false), (20, false)],
    [(13, true), (20, true), (22, true)],
    [(13, true), (20, true), (27, true)],
    [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)],
    [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)],
    [(37, true), (46, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check2 : rup [(14, false), (21, false), (31, false), (24, false), (17, true), (18, true)] hints2 = true := by rfl

def hints3 : List Clause := [
    [(14, false), (21, false), (48, false), (17, true), (18, false)],
    [(14, false), (21, false), (31, false), (24, false), (17, true), (18, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check3 : rup [(14, false), (21, false), (31, false), (48, false), (24, false), (17, true)] hints3 = true := by rfl

def hints4 : List Clause := [
    [(14, false), (21, false), (38, false), (17, false)],
    [(14, false), (21, false), (31, false), (48, false), (24, false), (17, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check4 : rup [(14, false), (21, false), (31, false), (38, false), (48, false), (24, false)] hints4 = true := by rfl

def hints5 : List Clause := [
    [(10, true)],
    [(15, true)],
    [(14, false), (21, false), (38, false), (17, false)],
    [(14, false), (21, false), (48, false), (17, true), (18, false)],
    [(10, false), (15, false), (23, false)],
    [(17, true), (18, true), (23, true), (24, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check5 : rup [(14, false), (21, false), (38, false), (48, false), (24, true)] hints5 = true := by rfl

def hints6 : List Clause := [
    [(14, false), (21, false), (31, false), (38, false), (48, false), (24, false)],
    [(14, false), (21, false), (38, false), (48, false), (24, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check6 : rup [(14, false), (21, false), (31, false), (38, false), (48, false)] hints6 = true := by rfl

def hints7 : List Clause := [
    [(18, true), (48, true)],
    [(33, true), (48, true)],
    [(39, true), (48, true)],
    [(10, true)],
    [(15, true)],
    [(10, false), (13, false), (21, false)],
    [(10, false), (15, false), (23, false)],
    [(12, true), (13, true)],
    [(11, true), (23, true)],
    [(10, false), (12, false), (20, false)],
    [(11, false), (12, false), (18, false), (27, false), (33, false), (39, false)],
    [(13, true), (20, true), (27, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check7 : rup [(21, false), (48, true)] hints7 = true := by rfl

def hints8 : List Clause := [
    [(14, false), (21, false), (31, false), (38, false), (48, false)],
    [(21, false), (48, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check8 : rup [(14, false), (21, false), (31, false), (38, false)] hints8 = true := by rfl

def hints9 : List Clause := [
    [(17, true), (38, true)],
    [(25, true), (38, true)],
    [(38, true), (47, true)],
    [(10, true)],
    [(10, false), (13, false), (21, false)],
    [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)],
    [(12, true), (13, true)],
    [(13, true), (20, true), (22, true)],
    [(10, false), (12, false), (20, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check9 : rup [(14, false), (21, false), (38, true)] hints9 = true := by rfl

def hints10 : List Clause := [
    [(14, false), (21, false), (31, false), (38, false)],
    [(14, false), (21, false), (38, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check10 : rup [(14, false), (21, false), (31, false)] hints10 = true := by rfl

def hints11 : List Clause := [
    [(16, true), (31, true)],
    [(24, true), (31, true)],
    [(31, true), (46, true)],
    [(10, true)],
    [(10, false), (13, false), (21, false)],
    [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)],
    [(12, true), (13, true)],
    [(13, true), (20, true), (22, true)],
    [(10, false), (12, false), (20, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check11 : rup [(14, false), (21, false), (31, true)] hints11 = true := by rfl

def hints12 : List Clause := [
    [(14, false), (21, false), (31, false)],
    [(14, false), (21, false), (31, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check12 : rup [(14, false), (21, false)] hints12 = true := by rfl

def hints13 : List Clause := [
    [(10, true)],
    [(15, true)],
    [(10, false), (12, false), (20, false)],
    [(10, false), (15, false), (23, false)],
    [(12, true), (13, true)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(12, true), (21, true), (29, true)],
    [(13, false), (15, false), (41, false)],
    [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)],
    [(23, true), (41, true), (45, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check13 : rup [(14, false), (21, true), (20, false)] hints13 = true := by rfl

def hints14 : List Clause := [
    [(10, true)],
    [(15, true)],
    [(20, true), (21, true), (29, true)],
    [(10, false), (15, false), (23, false)],
    [(23, true), (30, true)],
    [(11, true), (23, true)],
    [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)],
    [(23, true), (36, true), (45, true)],
    [(23, true), (41, true), (45, true)],
    [(12, false), (15, false), (36, false)],
    [(13, false), (15, false), (41, false)],
    [(12, true), (13, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check14 : rup [(14, false), (21, true), (20, true)] hints14 = true := by rfl

def hints15 : List Clause := [
    [(14, false), (21, true), (20, false)],
    [(14, false), (21, true), (20, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check15 : rup [(14, false), (21, true)] hints15 = true := by rfl

def hints16 : List Clause := [
    [(14, false), (21, false)],
    [(14, false), (21, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check16 : rup [(14, false)] hints16 = true := by rfl

def hints17 : List Clause := [
    [(10, true)],
    [(10, false), (13, false), (21, false)],
    [(12, true), (13, true), (14, true)],
    [(13, true), (14, true), (20, true)],
    [(10, false), (12, false), (20, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check17 : rup [(14, true), (21, false)] hints17 = true := by rfl

def hints18 : List Clause := [
    [(10, true)],
    [(14, true), (20, true), (21, true)],
    [(12, true), (14, true), (21, true)],
    [(10, false), (12, false), (20, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check18 : rup [(14, true), (21, true)] hints18 = true := by rfl

def hints19 : List Clause := [
    [(14, true), (21, false)],
    [(14, true), (21, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check19 : rup [(14, true)] hints19 = true := by rfl

def hints20 : List Clause := [
    [(14, false)],
    [(14, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check20 : rup [] hints20 = true := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem no_assignment (a : Nat → Bool)
    (c329 : CNF.Clause.eval a [(23, true), (36, true), (45, true)] = true)
    (c330 : CNF.Clause.eval a [(23, true), (41, true), (45, true)] = true)
    (c336 : CNF.Clause.eval a [(16, true), (31, true)] = true)
    (c340 : CNF.Clause.eval a [(24, true), (31, true)] = true)
    (c346 : CNF.Clause.eval a [(31, true), (46, true)] = true)
    (c348 : CNF.Clause.eval a [(37, true), (46, true)] = true)
    (c352 : CNF.Clause.eval a [(17, true), (38, true)] = true)
    (c355 : CNF.Clause.eval a [(25, true), (32, true)] = true)
    (c356 : CNF.Clause.eval a [(25, true), (38, true)] = true)
    (c361 : CNF.Clause.eval a [(32, true), (47, true)] = true)
    (c363 : CNF.Clause.eval a [(38, true), (47, true)] = true)
    (c369 : CNF.Clause.eval a [(18, true), (48, true)] = true)
    (c370 : CNF.Clause.eval a [(26, true), (33, true)] = true)
    (c371 : CNF.Clause.eval a [(26, true), (39, true)] = true)
    (c376 : CNF.Clause.eval a [(33, true), (48, true)] = true)
    (c378 : CNF.Clause.eval a [(39, true), (48, true)] = true)
    (c380 : CNF.Clause.eval a [(10, false), (12, false), (20, false)] = true)
    (c381 : CNF.Clause.eval a [(10, false), (13, false), (21, false)] = true)
    (c382 : CNF.Clause.eval a [(10, false), (15, false), (23, false)] = true)
    (c383 : CNF.Clause.eval a [(12, false), (15, false), (36, false)] = true)
    (c384 : CNF.Clause.eval a [(13, false), (15, false), (41, false)] = true)
    (c396 : CNF.Clause.eval a [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)] = true)
    (c397 : CNF.Clause.eval a [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)] = true)
    (c398 : CNF.Clause.eval a [(10, false), (14, false), (18, false), (22, false), (26, false), (48, false)] = true)
    (c400 : CNF.Clause.eval a [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)] = true)
    (c401 : CNF.Clause.eval a [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)] = true)
    (c402 : CNF.Clause.eval a [(11, false), (12, false), (18, false), (27, false), (33, false), (39, false)] = true)
    (c407 : CNF.Clause.eval a [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)] = true)
    (c412 : CNF.Clause.eval a [(10, true)] = true)
    (c413 : CNF.Clause.eval a [(12, true), (13, true), (14, true)] = true)
    (c414 : CNF.Clause.eval a [(12, true), (13, true)] = true)
    (c416 : CNF.Clause.eval a [(15, true), (17, true), (18, true)] = true)
    (c420 : CNF.Clause.eval a [(15, true), (17, true)] = true)
    (c422 : CNF.Clause.eval a [(15, true)] = true)
    (c425 : CNF.Clause.eval a [(20, true), (21, true), (29, true)] = true)
    (c442 : CNF.Clause.eval a [(23, true), (30, true)] = true)
    (c463 : CNF.Clause.eval a [(13, true), (14, true), (20, true)] = true)
    (c464 : CNF.Clause.eval a [(13, true), (20, true), (22, true)] = true)
    (c465 : CNF.Clause.eval a [(13, true), (20, true), (27, true)] = true)
    (c473 : CNF.Clause.eval a [(11, true), (23, true)] = true)
    (c477 : CNF.Clause.eval a [(17, true), (18, true), (23, true), (24, true)] = true)
    (c480 : CNF.Clause.eval a [(14, true), (20, true), (21, true)] = true)
    (c482 : CNF.Clause.eval a [(12, true), (14, true), (21, true)] = true)
    (c484 : CNF.Clause.eval a [(16, true), (17, true), (18, true), (23, true)] = true)
    (c496 : CNF.Clause.eval a [(12, true), (21, true), (29, true)] = true)
    : False := by
    have c497 := rup_sound [(14, false), (21, false), (38, false), (17, false)] hints0 check0 a (holds_cons a c412 (holds_cons a c422 (holds_cons a c381 (holds_cons a c382 (holds_cons a c414 (holds_cons a c473 (holds_cons a c380 (holds_cons a c464 (holds_cons a c465 (holds_cons a c401 (holds_cons a c355 (holds_cons a c361 (holds_cons a c397 (holds_nil a))))))))))))))
    have c498 := rup_sound [(14, false), (21, false), (48, false), (17, true), (18, false)] hints1 check1 a (holds_cons a c412 (holds_cons a c420 (holds_cons a c381 (holds_cons a c382 (holds_cons a c414 (holds_cons a c473 (holds_cons a c380 (holds_cons a c464 (holds_cons a c465 (holds_cons a c398 (holds_cons a c370 (holds_cons a c371 (holds_cons a c402 (holds_nil a))))))))))))))
    have c499 := rup_sound [(14, false), (21, false), (31, false), (24, false), (17, true), (18, true)] hints2 check2 a (holds_cons a c412 (holds_cons a c416 (holds_cons a c381 (holds_cons a c382 (holds_cons a c414 (holds_cons a c473 (holds_cons a c484 (holds_cons a c380 (holds_cons a c464 (holds_cons a c465 (holds_cons a c396 (holds_cons a c400 (holds_cons a c348 (holds_nil a))))))))))))))
    have c500 := rup_sound [(14, false), (21, false), (31, false), (48, false), (24, false), (17, true)] hints3 check3 a (holds_cons a c498 (holds_cons a c499 (holds_nil a)))
    have c501 := rup_sound [(14, false), (21, false), (31, false), (38, false), (48, false), (24, false)] hints4 check4 a (holds_cons a c497 (holds_cons a c500 (holds_nil a)))
    have c502 := rup_sound [(14, false), (21, false), (38, false), (48, false), (24, true)] hints5 check5 a (holds_cons a c412 (holds_cons a c422 (holds_cons a c497 (holds_cons a c498 (holds_cons a c382 (holds_cons a c477 (holds_nil a)))))))
    have c503 := rup_sound [(14, false), (21, false), (31, false), (38, false), (48, false)] hints6 check6 a (holds_cons a c501 (holds_cons a c502 (holds_nil a)))
    have c504 := rup_sound [(21, false), (48, true)] hints7 check7 a (holds_cons a c369 (holds_cons a c376 (holds_cons a c378 (holds_cons a c412 (holds_cons a c422 (holds_cons a c381 (holds_cons a c382 (holds_cons a c414 (holds_cons a c473 (holds_cons a c380 (holds_cons a c402 (holds_cons a c465 (holds_nil a)))))))))))))
    have c505 := rup_sound [(14, false), (21, false), (31, false), (38, false)] hints8 check8 a (holds_cons a c503 (holds_cons a c504 (holds_nil a)))
    have c506 := rup_sound [(14, false), (21, false), (38, true)] hints9 check9 a (holds_cons a c352 (holds_cons a c356 (holds_cons a c363 (holds_cons a c412 (holds_cons a c381 (holds_cons a c397 (holds_cons a c414 (holds_cons a c464 (holds_cons a c380 (holds_nil a))))))))))
    have c507 := rup_sound [(14, false), (21, false), (31, false)] hints10 check10 a (holds_cons a c505 (holds_cons a c506 (holds_nil a)))
    have c508 := rup_sound [(14, false), (21, false), (31, true)] hints11 check11 a (holds_cons a c336 (holds_cons a c340 (holds_cons a c346 (holds_cons a c412 (holds_cons a c381 (holds_cons a c396 (holds_cons a c414 (holds_cons a c464 (holds_cons a c380 (holds_nil a))))))))))
    have c509 := rup_sound [(14, false), (21, false)] hints12 check12 a (holds_cons a c507 (holds_cons a c508 (holds_nil a)))
    have c510 := rup_sound [(14, false), (21, true), (20, false)] hints13 check13 a (holds_cons a c412 (holds_cons a c422 (holds_cons a c380 (holds_cons a c382 (holds_cons a c414 (holds_cons a c442 (holds_cons a c473 (holds_cons a c496 (holds_cons a c384 (holds_cons a c407 (holds_cons a c330 (holds_nil a))))))))))))
    have c511 := rup_sound [(14, false), (21, true), (20, true)] hints14 check14 a (holds_cons a c412 (holds_cons a c422 (holds_cons a c425 (holds_cons a c382 (holds_cons a c442 (holds_cons a c473 (holds_cons a c407 (holds_cons a c329 (holds_cons a c330 (holds_cons a c383 (holds_cons a c384 (holds_cons a c414 (holds_nil a)))))))))))))
    have c512 := rup_sound [(14, false), (21, true)] hints15 check15 a (holds_cons a c510 (holds_cons a c511 (holds_nil a)))
    have c513 := rup_sound [(14, false)] hints16 check16 a (holds_cons a c509 (holds_cons a c512 (holds_nil a)))
    have c514 := rup_sound [(14, true), (21, false)] hints17 check17 a (holds_cons a c412 (holds_cons a c381 (holds_cons a c413 (holds_cons a c463 (holds_cons a c380 (holds_nil a))))))
    have c515 := rup_sound [(14, true), (21, true)] hints18 check18 a (holds_cons a c412 (holds_cons a c480 (holds_cons a c482 (holds_cons a c380 (holds_nil a)))))
    have c516 := rup_sound [(14, true)] hints19 check19 a (holds_cons a c514 (holds_cons a c515 (holds_nil a)))
    have c517 := rup_sound [] hints20 check20 a (holds_cons a c513 (holds_cons a c516 (holds_nil a)))
    exact Bool.false_ne_true c517

end W868.DirectN111x12x13x24x1

#print axioms W868.DirectN111x12x13x24x1.no_assignment
