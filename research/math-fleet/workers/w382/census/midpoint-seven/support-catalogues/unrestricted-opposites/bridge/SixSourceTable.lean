import SixSourceSemantics
import SevenSourceWords

namespace Erdos142Interval90.SixSiteBridge
open FourTermInterval Erdos142Interval90.CentralFibre
open Erdos142Interval90.SixSiteOpposites Erdos142Interval90.SevenProjection

def wordRows : List (Nat × List Nat) :=
  [(219, words219),
   (311, words311),
   (461, words461),
   (571, words571),
   (679, words679),
   (791, words791),
   (795, words795),
   (797, words797),
   (819, words819),
   (822, words822),
   (870, words870),
   (917, words917),
   (1133, words1133),
   (1181, words1181),
   (1191, words1191),
   (1205, words1205),
   (1325, words1325),
   (1337, words1337),
   (1351, words1351),
   (1355, words1355),
   (1358, words1358),
   (1385, words1385),
   (1457, words1457),
   (1590, words1590),
   (1635, words1635),
   (1638, words1638),
   (1644, words1644),
   (1733, words1733),
   (1740, words1740),
   (1829, words1829),
   (1834, words1834),
   (2103, words2103),
   (2265, words2265),
   (2277, words2277),
   (2331, words2331),
   (2403, words2403),
   (2439, words2439),
   (2443, words2443),
   (2451, words2451),
   (2457, words2457),
   (2505, words2505),
   (2506, words2506),
   (2587, words2587),
   (2589, words2589),
   (2631, words2631),
   (2638, words2638),
   (2643, words2643),
   (2650, words2650),
   (2674, words2674),
   (2701, words2701),
   (2702, words2702),
   (2710, words2710),
   (2764, words2764),
   (2858, words2858),
   (2865, words2865),
   (2968, words2968),
   (3130, words3130),
   (3155, words3155),
   (3174, words3174),
   (3178, words3178),
   (3211, words3211),
   (3241, words3241),
   (3267, words3267),
   (3270, words3270),
   (3274, words3274),
   (3276, words3276),
   (3349, words3349),
   (3363, words3363),
   (3397, words3397),
   (3468, words3468),
   (3480, words3480),
   (3591, words3591),
   (3621, words3621),
   (3626, words3626),
   (3633, words3633),
   (3668, words3668),
   (3729, words3729),
   (3736, words3736)]

private theorem keys : wordRows.map Prod.fst = sources := rfl

def HasCatalogues (rows : List (Nat × List Nat)) : Prop :=
  ∀ row ∈ rows, Alternatives row.1 21 row.2

theorem catalogue_cons {c : Nat} {words : List Nat} {rows : List (Nat × List Nat)}
    (first : Alternatives c 21 words) (later : HasCatalogues rows) :
    HasCatalogues ((c, words) :: rows) := by
  intro row member
  rcases List.mem_cons.mp member with eq | rest
  · subst row
    exact first
  · exact later row rest

theorem catalogue_nil : HasCatalogues [] := by
  intro row member
  cases member

theorem source_excluded {all : List Nat} (catalogues : HasCatalogues wordRows)
    (caps : ∀ w ∈ all, ExcludesTwenty w)
    (included : wordRows.all (fun row => row.2.all (fun w => decide (w < 2^45 ∧ w ∈ all))) = true)
    {c : Nat} (member : c ∈ sources) {s : Nat → Bool} (free : Free s 90)
    (selected : RightContains s c) (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  rw [←keys] at member
  obtain ⟨row, inRows, same⟩ := List.mem_map.mp member
  have rowOK := List.all_eq_true.mp included row inRows
  apply excluded_of_alternatives (catalogues row inRows) _ free (same.symm ▸ selected) left right
  intro w hw
  have h : w < 2^45 ∧ w ∈ all := of_decide_eq_true (List.all_eq_true.mp rowOK w hw)
  exact ⟨h.1, caps w h.2⟩

#print axioms source_excluded
end Erdos142Interval90.SixSiteBridge
