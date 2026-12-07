prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Data.List.Lemmas
/-! Four-level simple-prime path bounds for @ApolloLaboratory's two-marked valuation-six branch. -/
namespace E1052Force3967
private inductive Reject where
  | nil
  | node (n divisor : Nat) (below above : Reject)
private def valid : Reject → Bool
  | .nil => true
  | .node x d l r => decide (1 < d ∧ d < x ∧ x%d = 0) && valid l && valid r
private def rejected : Reject → Nat → Bool
  | .nil, _ => false
  | .node x _ l r, n =>
    if n < x then rejected l n else if x < n then rejected r n else true
private theorem genuine (t : Reject) (h : valid t = true) (n : Nat) (hn : rejected t n = true) :
    ∃ d, 1 < d ∧ d < n ∧ n%d = 0 := by
  induction t with
  | nil => simp [rejected] at hn
  | node x d l r il ir =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases lt : n < x
    · exact il h.1.2 (by simpa [rejected,lt] using hn)
    by_cases gt : x < n
    · exact ir h.2 (by simpa [rejected,lt,gt] using hn)
    have eq : x = n := by omega
    exact ⟨d,eq ▸ h.1.1⟩
private def table : Reject := (.node 8388583 7 (.node 1048441 17 (.node 159745 5 (.node 53251 11 (.node 28543 17 (.node 13825 5 (.node 7135 5 (.node 4855 5 .nil .nil) .nil) (.node 15871 59 .nil .nil)) (.node 32767 7 (.node 32761 181 .nil .nil) (.node 38845 5 .nil .nil))) (.node 114175 5 (.node 75265 5 (.node 65527 7 (.node 55303 29 .nil .nil) .nil) (.node 77695 5 .nil .nil)) (.node 131047 7 (.node 126973 7 .nil .nil) (.node 150535 5 .nil .nil)))) (.node 456703 13 (.node 301063 7 (.node 262141 11 (.node 221215 5 (.node 213007 53 .nil .nil) .nil) (.node 270721 11 .nil .nil)) (.node 310783 11 (.node 310765 5 .nil .nil) (.node 319495 5 .nil .nil))) (.node 638983 139 (.node 524191 19 (.node 507895 5 .nil .nil) (.node 621535 5 .nil .nil)) (.node 1015801 17 (.node 884863 7 .nil .nil) (.node 1015807 13 .nil .nil))))) (.node 2476093 197 (.node 1704061 587 (.node 1243063 89 (.node 1204255 5 (.node 1082887 13 (.node 1048567 13 .nil .nil) .nil) (.node 1204285 5 .nil .nil)) (.node 1277983 7 (.node 1243135 5 .nil .nil) (.node 1650811 683 .nil .nil))) (.node 2096887 13 (.node 2031583 1051 (.node 1826815 5 .nil .nil) (.node 2031607 587 .nil .nil)) (.node 2097151 7 (.node 2097145 5 .nil .nil) (.node 2408575 5 .nil .nil)))) (.node 4972255 5 (.node 4193767 41 (.node 4063207 19 (.node 3539455 5 (.node 2555935 5 .nil .nil) .nil) (.node 4063231 1567 .nil .nil)) (.node 4331551 7 (.node 4194295 5 .nil .nil) (.node 4817143 23 .nil .nil))) (.node 6816247 29 (.node 5111935 5 (.node 4972543 29 .nil .nil) (.node 6603247 7 .nil .nil)) (.node 8387551 137 (.node 7307263 17 .nil .nil) (.node 8388541 7 .nil .nil)))))) (.node 71247601 12119 (.node 29229055 5 (.node 16775071 1447 (.node 11875195 5 (.node 9634303 7 (.node 8392381 163 (.node 8388607 47 .nil .nil) .nil) (.node 9904375 5 .nil .nil)) (.node 16252831 7 (.node 13632505 5 .nil .nil) (.node 16252927 23 .nil .nil))) (.node 27264991 13 (.node 20447743 19 (.node 19890175 5 (.node 19268575 5 .nil .nil) .nil) (.node 26412991 11 .nil .nil)) (.node 27265021 7 (.node 27265015 5 .nil .nil) (.node 28315645 5 .nil .nil)))) (.node 39617503 71 (.node 33554431 31 (.node 33554335 5 (.node 32505721 37 (.node 32323963 7 .nil .nil) .nil) (.node 33554365 5 .nil .nil)) (.node 34652413 5821 (.node 33569527 181 .nil .nil) (.node 38537215 5 .nil .nil))) (.node 54530047 11 (.node 48483517 23 (.node 47500783 11 .nil .nil) (.node 54530023 31 .nil .nil)) (.node 65011711 19 (.node 56631295 5 .nil .nil) (.node 67108333 17 .nil .nil))))) (.node 520091581 347 (.node 218120095 5 (.node 134216671 229 (.node 130022887 23 (.node 113262583 7 (.node 109060063 7 .nil .nil) .nil) (.node 130022893 7 .nil .nil)) (.node 138609655 5 (.node 134217463 19 .nil .nil) (.node 142495207 17 .nil .nil))) (.node 436240351 569 (.node 268433335 5 (.node 218120173 197 .nil .nil) (.node 284990407 13 .nil .nil)) (.node 520091551 7 (.node 453050335 5 .nil .nil) (.node 520091575 5 .nil .nil)))) (.node 6979845565 5 (.node 1139961631 587 (.node 569980831 7 (.node 554438623 307 (.node 536869855 5 .nil .nil) .nil) (.node 872480695 5 .nil .nil)) (.node 2147466685 5 (.node 2080366327 13 .nil .nil) (.node 4160732605 5 .nil .nil))) (.node 34359466975 5 (.node 16642930423 7 (.node 8589866743 17 .nil .nil) (.node 27919382263 37 .nil .nil)) (.node 111677529055 5 (.node 66571721695 5 .nil .nil) (.node 266286889951 17 .nil .nil)))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem table_good : valid table = true := by decide +kernel

def primePass (p : Nat) : Bool := !rejected table p
theorem false_has_divisor {p : Nat} (h : primePass p = false) :
    ∃ d, 1 < d ∧ d < p ∧ p%d = 0 := by
  apply genuine table table_good p
  simpa [primePass] using h

private def scale : Nat := 1000000000000000
private def threshold : Nat := 3968
private def cutoff : Nat := 2^26
private def ceilDiv (n d : Nat) := (n+d-1)/d
private def full (q : Nat) := ceilDiv (scale*(2*q-1)) (q*(q-1))
private def mass : Nat → Nat → Nat
  | 0, q => full q
  | d+1, q => ceilDiv scale q +
      [2*q-1,8*q-1,32*q-1].foldl
        (fun best x => if primePass x then max best (mass d x) else best) (full (62*q-1))
private def cells (m : Nat) : List Nat :=
  (List.range 26).foldl (fun acc j =>
    let n := 2^(j+1)*m-1
    if threshold ≤ n ∧ n < cutoff ∧ n%3 = 1 ∧ primePass n = true then n::acc else acc) []
private def rootMass (m : Nat) : Nat :=
  (cells m).foldl (fun a q => a+mass 4 q) 0
private def topMass (labels : List Nat) : Nat :=
  labels.foldl (fun x d => [1,13313,39937].foldl (fun y m =>
    (cells (d*m)).foldl (fun a q => max a (mass 4 q)) y) x) 0
private def pureMass : Nat := [1,13313,39937].foldl (fun s m => s+rootMass m) 0
private def small31 := topMass [31,31*223,31*607,31*223*607]
private def small223 := topMass [223,31*223,223*607,31*223*607]
private def small607 := topMass [607,31*607,223*607,31*223*607]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem pureMass_verified : pureMass = 210554164241 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem small31_verified : small31 = 27429598632 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem small223_verified : small223 = 85118881 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem small607_verified : small607 = 58128666485 := by decide +kernel

#print axioms false_has_divisor
#print axioms pureMass_verified
#print axioms small31_verified
#print axioms small223_verified
#print axioms small607_verified
end E1052Force3967
