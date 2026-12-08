import Repeated41TailRows

namespace Repeated41TailRowsModerate
open Repeated41TailRows

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 35000

def rows0 : List (Nat × List Nat) := [(11, [397]), (13, [53]), (17, [137]), (19, [229]), (23, [277]), (31, [5581]), (37, [149]), (41, [10169])]

theorem checked0 : rows0.all rowB = true := by decide +kernel

def rows1 : List (Nat × List Nat) := [(43, [173]), (47, [3761]), (59, [1181]), (61, [733]), (67, [269]), (71, [569]), (73, [293]), (79, [317])]

theorem checked1 : rows1.all rowB = true := by decide +kernel

def rows2 : List (Nat × List Nat) := [(83, [997]), (89, [1069]), (97, [389]), (101, [809]), (103, [41201, 109]), (107, [857]), (109, [5669]), (113, [58309, 17])]

theorem checked2 : rows2.all rowB = true := by decide +kernel

def rows3 : List (Nat × List Nat) := [(127, [509]), (131, [269665073, 2140199, 29]), (137, [189061, 94531, 23633, 101]), (139, [557]), (149, [1789]), (163, [653]), (179, [31815461, 19]), (181, [9413])]

theorem checked3 : rows3.all rowB = true := by decide +kernel

def rows4 : List (Nat × List Nat) := [(191, [3821]), (193, [773]), (197, [4729]), (199, [797]), (211, [95110361, 587101, 373]), (223, [11597]), (227, [5449]), (229, [2749])]

theorem checked4 : rows4.all rowB = true := by decide +kernel

def rows5 : List (Nat × List Nat) := [(233, [3108221, 37]), (257, [28564009, 71]), (547, [67887077, 1616359, 17]), (641, [62248793, 1487])]

theorem checked5 : rows5.all rowB = true := by decide +kernel

def groups : List (List (Nat × List Nat)) := [rows0, rows1, rows2, rows3, rows4, rows5]

theorem certified {g row} (hg : g ∈ groups) (hr : row ∈ g) : rowB row=true := by
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.all_eq_true.mp checked0 _ hr
  · exact List.all_eq_true.mp checked1 _ hr
  · exact List.all_eq_true.mp checked2 _ hr
  · exact List.all_eq_true.mp checked3 _ hr
  · exact List.all_eq_true.mp checked4 _ hr
  · exact List.all_eq_true.mp checked5 _ hr

private theorem cover : ∀ d : Fin 241, 2 ≤ d.val → (d.val%8=1 ∨ d.val%8=3) →
    3 ∣ d.val ∨ 5 ∣ d.val ∨ 7 ∣ d.val ∨
      groups.any (fun g => g.any (fun r => decide (d.val % r.1 = 0))) = true := by decide +kernel

theorem divisor_lower {u : Nat} (no3 : ¬3∣u) (no5 : ¬5∣u) (no7 : ¬7∣u)
    (residues : ∀ d, d∣u → d%8=1 ∨ d%8=3)
    (noRow : ∀ r, rowB r=true → ¬r.1∣u) {d : Nat} (hd : d∣u) (nontrivial : 2≤d) : 241≤d := by
  by_cases lt : d<241
  · rcases cover ⟨d,lt⟩ nontrivial (residues d hd) with h|h|h|h
    · exact (no3 (Nat.dvd_trans h hd)).elim
    · exact (no5 (Nat.dvd_trans h hd)).elim
    · exact (no7 (Nat.dvd_trans h hd)).elim
    · obtain ⟨g,hg,hit⟩ := List.any_eq_true.mp h
      obtain ⟨r,hr,hdiv⟩ := List.any_eq_true.mp hit
      exact (noRow r (certified hg hr) (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hdiv)) hd)).elim
  · omega

end Repeated41TailRowsModerate
