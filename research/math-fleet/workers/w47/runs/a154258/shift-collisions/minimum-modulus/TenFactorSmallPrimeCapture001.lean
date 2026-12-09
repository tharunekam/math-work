import FiniteResiduePartitions
import TenFactorSampleValues
import TenFactorSmallPrimeEncoding

namespace A154258.TenFactorSmallPrimeCapture001

open TenFactorSampleValues TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

private def codes71 : Array Nat := #[
  0, 393, 387, 402, 0, 0, 378, 4109, 397, 354, 0, 360, 375, 400, 355, 0, 372, 356, 369, 370, 0, 388, 357, 368, 373, 4117, 391, 399, 385, 41353, 358, 382,
  392, 0, 398, 365, 371, 389, 53593, 45894, 395, 58693, 65833, 401, 390, 362, 0, 361, 367, 376, 394, 59713, 366, 47692, 384, 364, 57673, 363, 386, 359, 374, 0, 377, 396,
  0, 383, 0, 0, 379, 380, 381
]

def residues71 : Finset Nat := {1, 2, 3, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 68, 69, 70}

def code71 (residue : Nat) : Nat := (codes71[residue]?).getD 0

def parts71 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code71 residue)

def choice71 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code71 residue)

theorem partition71_checked :
    (Finset.range 255) ⊆ (residues71).biUnion parts71 ∧
    (∀ residue ∈ residues71,
      parts71 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts71 residue, values index % 71 = residue) ∧
      (2 < (parts71 residue).card →
        choice71 residue ∈ Finset.range 5148 ∧
        labels (choice71 residue) = (71 : Int) ∧
        parts71 residue = masks (choice71 residue))) := by
  decide +kernel

theorem prime71_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 71 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (71 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 71 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 71 residues71 parts71
    (Finset.range 5148) masks labels partition71_checked.1
    (fun r hr => (partition71_checked.2 r hr).1)
    (fun r hr => (partition71_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition71_checked.2 r member).2.2 big
  exact ⟨choice71 r, allowed, label, exact_mask⟩

#print axioms partition71_checked
#print axioms prime71_captured

private def codes73 : Array Nat := #[
  420, 419, 450, 449, 0, 448, 434, 409, 423, 403, 0, 421, 0, 47174, 404, 430, 4133, 405, 4113, 424, 0, 431, 406, 4109, 425, 447, 0, 46659, 443, 411, 407, 415,
  436, 413, 44429, 422, 417, 410, 445, 4105, 45631, 52827, 46146, 444, 44603, 414, 416, 0, 429, 446, 45449, 426, 412, 0, 48715, 46469, 435, 51569, 428, 408, 418, 0, 427, 0,
  441, 433, 442, 437, 432, 0, 438, 440, 439
]

def residues73 : Finset Nat := {0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 67, 68, 70, 71, 72}

def code73 (residue : Nat) : Nat := (codes73[residue]?).getD 0

def parts73 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code73 residue)

def choice73 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code73 residue)

theorem partition73_checked :
    (Finset.range 255) ⊆ (residues73).biUnion parts73 ∧
    (∀ residue ∈ residues73,
      parts73 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts73 residue, values index % 73 = residue) ∧
      (2 < (parts73 residue).card →
        choice73 residue ∈ Finset.range 5148 ∧
        labels (choice73 residue) = (73 : Int) ∧
        parts73 residue = masks (choice73 residue))) := by
  decide +kernel

theorem prime73_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 73 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (73 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 73 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 73 residues73 parts73
    (Finset.range 5148) masks labels partition73_checked.1
    (fun r hr => (partition73_checked.2 r hr).1)
    (fun r hr => (partition73_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition73_checked.2 r member).2.2 big
  exact ⟨choice73 r, allowed, label, exact_mask⟩

#print axioms partition73_checked
#print axioms prime73_captured

private def codes79 : Array Nat := #[
  476, 486, 485, 484, 471, 0, 487, 457, 0, 451, 0, 479, 0, 494, 452, 0, 475, 453, 463, 0, 0, 458, 454, 480, 459, 481, 52308, 0, 467, 0, 4101, 0,
  466, 0, 0, 489, 482, 0, 469, 0, 461, 0, 0, 488, 493, 470, 0, 0, 472, 0, 468, 0, 474, 0, 0, 478, 0, 0, 0, 455, 490, 0, 0, 492,
  473, 462, 0, 460, 491, 0, 464, 0, 0, 0, 456, 465, 0, 477, 483
]

def residues79 : Finset Nat := {0, 1, 2, 3, 4, 6, 7, 9, 11, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 30, 32, 35, 36, 38, 40, 43, 44, 45, 48, 50, 52, 55, 59, 60, 63, 64, 65, 67, 68, 70, 74, 75, 77, 78}

def code79 (residue : Nat) : Nat := (codes79[residue]?).getD 0

def parts79 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code79 residue)

def choice79 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code79 residue)

theorem partition79_checked :
    (Finset.range 255) ⊆ (residues79).biUnion parts79 ∧
    (∀ residue ∈ residues79,
      parts79 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts79 residue, values index % 79 = residue) ∧
      (2 < (parts79 residue).card →
        choice79 residue ∈ Finset.range 5148 ∧
        labels (choice79 residue) = (79 : Int) ∧
        parts79 residue = masks (choice79 residue))) := by
  decide +kernel

theorem prime79_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 79 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (79 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 79 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 79 residues79 parts79
    (Finset.range 5148) masks labels partition79_checked.1
    (fun r hr => (partition79_checked.2 r hr).1)
    (fun r hr => (partition79_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition79_checked.2 r member).2.2 big
  exact ⟨choice79 r, allowed, label, exact_mask⟩

#print axioms partition79_checked
#print axioms prime79_captured

private def codes83 : Array Nat := #[
  506, 520, 519, 517, 0, 516, 522, 509, 505, 495, 0, 0, 0, 0, 496, 0, 0, 497, 0, 0, 533, 0, 498, 0, 0, 521, 504, 528, 0, 507, 4101, 525,
  527, 0, 536, 524, 0, 0, 0, 0, 0, 535, 510, 523, 0, 0, 515, 531, 526, 0, 0, 511, 0, 0, 0, 501, 0, 503, 529, 499, 0, 512, 530, 0,
  534, 0, 514, 0, 502, 0, 500, 513, 0, 508, 0, 518, 0, 532, 0, 0, 0, 0, 0
]

def residues83 : Finset Nat := {0, 1, 2, 3, 5, 6, 7, 8, 9, 14, 17, 20, 22, 25, 26, 27, 29, 30, 31, 32, 34, 35, 41, 42, 43, 46, 47, 48, 51, 55, 57, 58, 59, 61, 62, 64, 66, 68, 70, 71, 73, 75, 77}

def code83 (residue : Nat) : Nat := (codes83[residue]?).getD 0

def parts83 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code83 residue)

def choice83 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code83 residue)

theorem partition83_checked :
    (Finset.range 255) ⊆ (residues83).biUnion parts83 ∧
    (∀ residue ∈ residues83,
      parts83 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts83 residue, values index % 83 = residue) ∧
      (2 < (parts83 residue).card →
        choice83 residue ∈ Finset.range 5148 ∧
        labels (choice83 residue) = (83 : Int) ∧
        parts83 residue = masks (choice83 residue))) := by
  decide +kernel

theorem prime83_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 83 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (83 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 83 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 83 residues83 parts83
    (Finset.range 5148) masks labels partition83_checked.1
    (fun r hr => (partition83_checked.2 r hr).1)
    (fun r hr => (partition83_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition83_checked.2 r member).2.2 big
  exact ⟨choice83 r, allowed, label, exact_mask⟩

#print axioms partition83_checked
#print axioms prime83_captured

private def codes89 : Array Nat := #[
  0, 558, 559, 557, 0, 0, 556, 0, 0, 537, 0, 0, 0, 0, 538, 0, 0, 539, 0, 0, 0, 0, 540, 0, 0, 553, 0, 0, 0, 0, 541, 0,
  0, 0, 0, 0, 0, 0, 555, 0, 0, 0, 0, 554, 0, 0, 544, 0, 0, 0, 0, 552, 0, 0, 0, 0, 0, 0, 0, 542, 0, 0, 0, 0,
  543, 0, 0, 551, 0, 0, 0, 0, 546, 0, 0, 560, 0, 0, 0, 0, 545, 0, 0, 547, 0, 0, 548, 550, 549
]

def residues89 : Finset Nat := {1, 2, 3, 6, 9, 14, 17, 22, 25, 30, 38, 43, 46, 51, 59, 64, 67, 72, 75, 80, 83, 86, 87, 88}

def code89 (residue : Nat) : Nat := (codes89[residue]?).getD 0

def parts89 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code89 residue)

def choice89 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code89 residue)

theorem partition89_checked :
    (Finset.range 255) ⊆ (residues89).biUnion parts89 ∧
    (∀ residue ∈ residues89,
      parts89 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts89 residue, values index % 89 = residue) ∧
      (2 < (parts89 residue).card →
        choice89 residue ∈ Finset.range 5148 ∧
        labels (choice89 residue) = (89 : Int) ∧
        parts89 residue = masks (choice89 residue))) := by
  decide +kernel

theorem prime89_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 89 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (89 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 89 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 89 residues89 parts89
    (Finset.range 5148) masks labels partition89_checked.1
    (fun r hr => (partition89_checked.2 r hr).1)
    (fun r hr => (partition89_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition89_checked.2 r member).2.2 big
  exact ⟨choice89 r, allowed, label, exact_mask⟩

#print axioms partition89_checked
#print axioms prime89_captured

private def codes97 : Array Nat := #[
  585, 601, 603, 602, 575, 4153, 592, 0, 579, 561, 64925, 4113, 0, 573, 562, 0, 590, 563, 4129, 0, 572, 0, 564, 4149, 0, 4125, 581, 4193, 570, 4145, 565, 0,
  0, 56765, 57785, 0, 0, 569, 594, 0, 574, 593, 0, 69500, 0, 60845, 0, 4205, 587, 571, 4185, 0, 4121, 0, 52795, 0, 567, 583, 0, 566, 589, 0, 0, 4109,
  4105, 0, 0, 577, 66965, 588, 4197, 576, 61865, 0, 67985, 595, 0, 586, 0, 62885, 584, 568, 0, 591, 580, 0, 58805, 4137, 596, 578, 0, 600, 69005, 582, 597, 598,
  599
]

def residues97 : Finset Nat := {0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 22, 23, 25, 26, 27, 28, 29, 30, 33, 34, 37, 38, 40, 41, 43, 45, 47, 48, 49, 50, 52, 54, 56, 57, 59, 60, 63, 64, 67, 68, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96}

def code97 (residue : Nat) : Nat := (codes97[residue]?).getD 0

def parts97 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code97 residue)

def choice97 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code97 residue)

theorem partition97_checked :
    (Finset.range 255) ⊆ (residues97).biUnion parts97 ∧
    (∀ residue ∈ residues97,
      parts97 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts97 residue, values index % 97 = residue) ∧
      (2 < (parts97 residue).card →
        choice97 residue ∈ Finset.range 5148 ∧
        labels (choice97 residue) = (97 : Int) ∧
        parts97 residue = masks (choice97 residue))) := by
  decide +kernel

theorem prime97_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 97 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (97 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 97 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 97 residues97 parts97
    (Finset.range 5148) masks labels partition97_checked.1
    (fun r hr => (partition97_checked.2 r hr).1)
    (fun r hr => (partition97_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition97_checked.2 r member).2.2 big
  exact ⟨choice97 r, allowed, label, exact_mask⟩

#print axioms partition97_checked
#print axioms prime97_captured

private def codes101 : Array Nat := #[
  0, 655, 656, 654, 617, 641, 653, 0, 0, 604, 0, 0, 0, 645, 605, 626, 646, 606, 639, 0, 0, 0, 607, 632, 634, 619, 613, 630, 642, 0, 4101, 0,
  0, 647, 618, 614, 0, 0, 637, 624, 0, 612, 0, 636, 0, 0, 0, 0, 0, 41273, 0, 625, 609, 0, 621, 0, 611, 0, 0, 608, 643, 0, 623, 0,
  622, 0, 0, 0, 36173, 648, 0, 0, 650, 638, 0, 0, 0, 615, 640, 0, 0, 616, 633, 631, 0, 649, 635, 0, 0, 627, 644, 0, 0, 628, 0, 651,
  620, 629, 652, 610, 0
]

def residues101 : Finset Nat := {1, 2, 3, 4, 5, 6, 9, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 30, 33, 34, 35, 38, 39, 41, 43, 49, 51, 52, 54, 56, 59, 60, 62, 64, 68, 69, 72, 73, 77, 78, 81, 82, 83, 85, 86, 89, 90, 93, 95, 96, 97, 98, 99}

def code101 (residue : Nat) : Nat := (codes101[residue]?).getD 0

def parts101 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code101 residue)

def choice101 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code101 residue)

theorem partition101_checked :
    (Finset.range 255) ⊆ (residues101).biUnion parts101 ∧
    (∀ residue ∈ residues101,
      parts101 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts101 residue, values index % 101 = residue) ∧
      (2 < (parts101 residue).card →
        choice101 residue ∈ Finset.range 5148 ∧
        labels (choice101 residue) = (101 : Int) ∧
        parts101 residue = masks (choice101 residue))) := by
  decide +kernel

theorem prime101_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 101 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (101 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 101 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 101 residues101 parts101
    (Finset.range 5148) masks labels partition101_checked.1
    (fun r hr => (partition101_checked.2 r hr).1)
    (fun r hr => (partition101_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition101_checked.2 r member).2.2 big
  exact ⟨choice101 r, allowed, label, exact_mask⟩

#print axioms partition101_checked
#print axioms prime101_captured

private def codes103 : Array Nat := #[
  4181, 4234, 40331, 40072, 675, 692, 39303, 700, 0, 40449, 677, 687, 51246, 706, 657, 4225, 69492, 658, 668, 52274, 4214, 665, 659, 0, 61011, 693, 0, 699, 676, 53302, 660, 670,
  4209, 697, 4133, 0, 4169, 52787, 701, 694, 695, 0, 4215, 683, 678, 688, 0, 673, 672, 43792, 662, 703, 664, 47134, 671, 56386, 669, 0, 696, 661, 685, 690, 27937, 702,
  704, 60498, 35917, 0, 0, 0, 698, 0, 68722, 55100, 705, 666, 0, 0, 68207, 63324, 0, 679, 46619, 691, 36441, 674, 684, 54843, 0, 44050, 667, 4226, 686, 663, 680, 0,
  61526, 49960, 689, 42764, 681, 48932, 682
]

def residues103 : Finset Nat := {0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 70, 72, 73, 74, 75, 78, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102}

def code103 (residue : Nat) : Nat := (codes103[residue]?).getD 0

def parts103 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code103 residue)

def choice103 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code103 residue)

theorem partition103_checked :
    (Finset.range 255) ⊆ (residues103).biUnion parts103 ∧
    (∀ residue ∈ residues103,
      parts103 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts103 residue, values index % 103 = residue) ∧
      (2 < (parts103 residue).card →
        choice103 residue ∈ Finset.range 5148 ∧
        labels (choice103 residue) = (103 : Int) ∧
        parts103 residue = masks (choice103 residue))) := by
  decide +kernel

theorem prime103_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 103 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (103 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 103 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 103 residues103 parts103
    (Finset.range 5148) masks labels partition103_checked.1
    (fun r hr => (partition103_checked.2 r hr).1)
    (fun r hr => (partition103_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition103_checked.2 r member).2.2 big
  exact ⟨choice103 r, allowed, label, exact_mask⟩

#print axioms partition103_checked
#print axioms prime103_captured

private def codes107 : Array Nat := #[
  0, 743, 744, 742, 0, 738, 733, 740, 0, 707, 0, 0, 0, 0, 708, 0, 0, 709, 0, 0, 732, 719, 710, 0, 0, 0, 0, 0, 726, 0, 711, 0,
  0, 0, 0, 720, 725, 718, 0, 730, 0, 728, 0, 741, 715, 0, 713, 0, 724, 0, 0, 0, 0, 0, 0, 0, 731, 0, 722, 712, 0, 736, 727, 729,
  0, 0, 721, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 717, 0, 0, 714, 0, 739, 0, 0, 0, 0, 716, 0, 0, 735, 0, 0, 737, 0,
  0, 0, 0, 0, 0, 0, 0, 734, 0, 0, 723
]

def residues107 : Finset Nat := {1, 2, 3, 5, 6, 7, 9, 14, 17, 20, 21, 22, 28, 30, 35, 36, 37, 39, 41, 43, 44, 46, 48, 56, 58, 59, 61, 62, 63, 66, 78, 81, 83, 88, 91, 94, 103, 106}

def code107 (residue : Nat) : Nat := (codes107[residue]?).getD 0

def parts107 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code107 residue)

def choice107 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code107 residue)

theorem partition107_checked :
    (Finset.range 255) ⊆ (residues107).biUnion parts107 ∧
    (∀ residue ∈ residues107,
      parts107 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts107 residue, values index % 107 = residue) ∧
      (2 < (parts107 residue).card →
        choice107 residue ∈ Finset.range 5148 ∧
        labels (choice107 residue) = (107 : Int) ∧
        parts107 residue = masks (choice107 residue))) := by
  decide +kernel

theorem prime107_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 107 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (107 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 107 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 107 residues107 parts107
    (Finset.range 5148) masks labels partition107_checked.1
    (fun r hr => (partition107_checked.2 r hr).1)
    (fun r hr => (partition107_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition107_checked.2 r member).2.2 big
  exact ⟨choice107 r, allowed, label, exact_mask⟩

#print axioms partition107_checked
#print axioms prime107_captured

private def codes109 : Array Nat := #[
  0, 793, 794, 763, 765, 790, 792, 784, 0, 745, 757, 0, 756, 0, 746, 0, 758, 747, 0, 786, 0, 0, 748, 0, 0, 0, 0, 0, 755, 0, 749, 0,
  0, 766, 779, 0, 0, 0, 0, 780, 753, 0, 0, 791, 751, 0, 762, 0, 0, 0, 761, 0, 0, 0, 0, 0, 0, 0, 0, 750, 0, 0, 0, 785,
  0, 767, 771, 0, 0, 770, 754, 0, 0, 0, 0, 752, 788, 0, 0, 789, 0, 781, 0, 0, 0, 0, 0, 778, 0, 0, 764, 0, 772, 768, 0, 774,
  0, 782, 0, 783, 777, 0, 760, 773, 769, 787, 759, 776, 775
]

def residues109 : Finset Nat := {1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 16, 17, 19, 22, 28, 30, 33, 34, 39, 40, 43, 44, 46, 50, 59, 63, 65, 66, 69, 70, 75, 76, 79, 81, 87, 90, 92, 93, 95, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108}

def code109 (residue : Nat) : Nat := (codes109[residue]?).getD 0

def parts109 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code109 residue)

def choice109 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code109 residue)

theorem partition109_checked :
    (Finset.range 255) ⊆ (residues109).biUnion parts109 ∧
    (∀ residue ∈ residues109,
      parts109 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts109 residue, values index % 109 = residue) ∧
      (2 < (parts109 residue).card →
        choice109 residue ∈ Finset.range 5148 ∧
        labels (choice109 residue) = (109 : Int) ∧
        parts109 residue = masks (choice109 residue))) := by
  decide +kernel

theorem prime109_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 109 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (109 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 109 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 109 residues109 parts109
    (Finset.range 5148) masks labels partition109_checked.1
    (fun r hr => (partition109_checked.2 r hr).1)
    (fun r hr => (partition109_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition109_checked.2 r member).2.2 big
  exact ⟨choice109 r, allowed, label, exact_mask⟩

#print axioms partition109_checked
#print axioms prime109_captured

private def codes113 : Array Nat := #[
  0, 829, 834, 833, 810, 0, 832, 0, 0, 795, 0, 836, 808, 0, 796, 822, 0, 797, 0, 0, 0, 0, 798, 0, 0, 0, 826, 0, 0, 0, 4101, 0,
  802, 0, 803, 0, 0, 0, 835, 0, 800, 804, 809, 830, 0, 0, 0, 0, 0, 0, 823, 0, 0, 0, 820, 0, 0, 0, 0, 799, 0, 0, 0, 801,
  0, 0, 0, 0, 0, 0, 812, 828, 825, 821, 0, 814, 0, 0, 0, 824, 0, 837, 0, 0, 0, 0, 0, 805, 0, 0, 0, 819, 0, 0, 0, 0,
  813, 0, 831, 838, 0, 827, 806, 0, 818, 0, 0, 815, 0, 807, 816, 817, 811
]

def residues113 : Finset Nat := {1, 2, 3, 4, 6, 9, 11, 12, 14, 15, 17, 22, 26, 30, 32, 34, 38, 40, 41, 42, 43, 50, 54, 59, 63, 70, 71, 72, 73, 75, 79, 81, 87, 91, 96, 98, 99, 101, 102, 104, 107, 109, 110, 111, 112}

def code113 (residue : Nat) : Nat := (codes113[residue]?).getD 0

def parts113 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code113 residue)

def choice113 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code113 residue)

theorem partition113_checked :
    (Finset.range 255) ⊆ (residues113).biUnion parts113 ∧
    (∀ residue ∈ residues113,
      parts113 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts113 residue, values index % 113 = residue) ∧
      (2 < (parts113 residue).card →
        choice113 residue ∈ Finset.range 5148 ∧
        labels (choice113 residue) = (113 : Int) ∧
        parts113 residue = masks (choice113 residue))) := by
  decide +kernel

theorem prime113_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 113 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (113 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 113 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 113 residues113 parts113
    (Finset.range 5148) masks labels partition113_checked.1
    (fun r hr => (partition113_checked.2 r hr).1)
    (fun r hr => (partition113_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition113_checked.2 r member).2.2 big
  exact ⟨choice113 r, allowed, label, exact_mask⟩

#print axioms partition113_checked
#print axioms prime113_captured

private def codes127 : Array Nat := #[
  4341, 47772, 891, 870, 4105, 0, 879, 890, 875, 839, 0, 31053, 0, 4161, 4098, 851, 4125, 840, 884, 867, 4149, 844, 841, 4209, 883, 0, 843, 0, 850, 869, 56581, 0,
  0, 19761, 62945, 845, 4349, 4281, 4273, 50513, 4169, 0, 0, 863, 889, 0, 0, 886, 860, 877, 4109, 873, 0, 0, 4241, 872, 882, 856, 862, 842, 878, 0, 66013, 0,
  4289, 859, 43333, 0, 885, 855, 0, 848, 4205, 4345, 888, 887, 0, 861, 4329, 4189, 4213, 876, 866, 880, 0, 854, 846, 0, 0, 4193, 67662, 0, 852, 0, 847, 864,
  0, 4237, 4261, 0, 868, 0, 865, 0, 857, 4245, 0, 0, 0, 0, 0, 4285, 871, 0, 4259, 45349, 0, 849, 881, 4309, 874, 0, 0, 853, 0, 0, 858
]

def residues127 : Finset Nat := {0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 89, 90, 92, 94, 95, 97, 98, 100, 102, 104, 105, 111, 112, 114, 115, 117, 118, 119, 120, 123, 126}

def code127 (residue : Nat) : Nat := (codes127[residue]?).getD 0

def parts127 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code127 residue)

def choice127 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code127 residue)

theorem partition127_checked :
    (Finset.range 255) ⊆ (residues127).biUnion parts127 ∧
    (∀ residue ∈ residues127,
      parts127 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts127 residue, values index % 127 = residue) ∧
      (2 < (parts127 residue).card →
        choice127 residue ∈ Finset.range 5148 ∧
        labels (choice127 residue) = (127 : Int) ∧
        parts127 residue = masks (choice127 residue))) := by
  decide +kernel

theorem prime127_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 127 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (127 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 127 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 127 residues127 parts127
    (Finset.range 5148) masks labels partition127_checked.1
    (fun r hr => (partition127_checked.2 r hr).1)
    (fun r hr => (partition127_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition127_checked.2 r member).2.2 big
  exact ⟨choice127 r, allowed, label, exact_mask⟩

#print axioms partition127_checked
#print axioms prime127_captured

private def codes131 : Array Nat := #[
  911, 899, 898, 897, 0, 0, 900, 4169, 0, 892, 4237, 37213, 929, 4317, 4098, 916, 0, 893, 922, 4261, 0, 0, 894, 29969, 0, 0, 0, 939, 29526, 910, 895, 0,
  4188, 945, 4157, 903, 23873, 35085, 4265, 4133, 4137, 934, 915, 901, 0, 933, 4193, 0, 914, 28251, 64929, 0, 0, 920, 0, 0, 4205, 918, 0, 896, 4153, 4297, 943, 4281,
  4345, 0, 936, 0, 921, 0, 941, 0, 0, 906, 0, 924, 917, 908, 0, 0, 935, 930, 4165, 4249, 928, 909, 4241, 944, 0, 4245, 0, 0, 912, 919, 0, 0,
  0, 907, 4277, 0, 942, 0, 932, 938, 913, 0, 29271, 904, 925, 4289, 4181, 927, 940, 28506, 902, 4229, 926, 0, 0, 923, 937, 931, 0, 0, 905, 4177, 0, 66825,
  0, 0, 0
]

def residues131 : Finset Nat := {0, 1, 2, 3, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 49, 50, 53, 56, 57, 59, 60, 61, 62, 63, 64, 66, 68, 70, 73, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 89, 92, 93, 97, 98, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 124, 125, 127}

def code131 (residue : Nat) : Nat := (codes131[residue]?).getD 0

def parts131 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code131 residue)

def choice131 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code131 residue)

theorem partition131_checked :
    (Finset.range 255) ⊆ (residues131).biUnion parts131 ∧
    (∀ residue ∈ residues131,
      parts131 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts131 residue, values index % 131 = residue) ∧
      (2 < (parts131 residue).card →
        choice131 residue ∈ Finset.range 5148 ∧
        labels (choice131 residue) = (131 : Int) ∧
        parts131 residue = masks (choice131 residue))) := by
  decide +kernel

theorem prime131_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 131 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (131 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 131 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 131 residues131 parts131
    (Finset.range 5148) masks labels partition131_checked.1
    (fun r hr => (partition131_checked.2 r hr).1)
    (fun r hr => (partition131_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition131_checked.2 r member).2.2 big
  exact ⟨choice131 r, allowed, label, exact_mask⟩

#print axioms partition131_checked
#print axioms prime131_captured

private def codes137 : Array Nat := #[
  0, 51020, 987, 986, 974, 0, 988, 39546, 0, 946, 0, 0, 0, 956, 947, 0, 952, 948, 0, 982, 963, 0, 949, 48980, 0, 0, 0, 0, 0, 0, 950, 968,
  0, 977, 975, 0, 31057, 969, 0, 43626, 985, 984, 0, 49746, 973, 44646, 0, 0, 0, 4226, 0, 0, 0, 0, 967, 991, 0, 0, 980, 951, 0, 962, 0, 0,
  43115, 0, 0, 39800, 41840, 965, 970, 0, 0, 960, 0, 0, 964, 0, 45666, 983, 0, 0, 957, 41075, 0, 0, 0, 0, 60966, 0, 0, 0, 955, 39035, 48726, 0,
  979, 971, 959, 0, 40566, 958, 0, 976, 38015, 0, 40820, 33097, 0, 0, 0, 0, 0, 0, 49235, 45920, 0, 42606, 981, 0, 48215, 954, 0, 961, 44135, 0, 0, 0,
  953, 0, 972, 978, 0, 966, 989, 990, 47195
]

def residues137 : Finset Nat := {1, 2, 3, 4, 6, 7, 9, 13, 14, 16, 17, 19, 20, 22, 23, 30, 31, 33, 34, 36, 37, 39, 40, 41, 43, 44, 45, 49, 54, 55, 58, 59, 61, 64, 67, 68, 69, 70, 73, 76, 78, 79, 82, 83, 88, 92, 93, 94, 96, 97, 98, 100, 101, 103, 104, 106, 107, 114, 115, 117, 118, 120, 121, 123, 124, 128, 130, 131, 133, 134, 135, 136}

def code137 (residue : Nat) : Nat := (codes137[residue]?).getD 0

def parts137 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code137 residue)

def choice137 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code137 residue)

theorem partition137_checked :
    (Finset.range 255) ⊆ (residues137).biUnion parts137 ∧
    (∀ residue ∈ residues137,
      parts137 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts137 residue, values index % 137 = residue) ∧
      (2 < (parts137 residue).card →
        choice137 residue ∈ Finset.range 5148 ∧
        labels (choice137 residue) = (137 : Int) ∧
        parts137 residue = masks (choice137 residue))) := by
  decide +kernel

theorem prime137_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 137 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (137 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 137 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 137 residues137 parts137
    (Finset.range 5148) masks labels partition137_checked.1
    (fun r hr => (partition137_checked.2 r hr).1)
    (fun r hr => (partition137_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition137_checked.2 r member).2.2 big
  exact ⟨choice137 r, allowed, label, exact_mask⟩

#print axioms partition137_checked
#print axioms prime137_captured

private def codes139 : Array Nat := #[
  1028, 1040, 1012, 1039, 0, 0, 1038, 30037, 31057, 992, 0, 0, 1025, 0, 993, 0, 1013, 994, 0, 1035, 0, 1031, 995, 0, 0, 0, 0, 0, 0, 1018, 996, 0,
  0, 1016, 0, 1003, 1021, 0, 1037, 0, 0, 0, 0, 1036, 1006, 0, 0, 0, 1005, 0, 0, 1026, 0, 0, 0, 1032, 0, 0, 0, 997, 0, 0, 0, 0,
  0, 1008, 0, 0, 0, 0, 0, 1014, 0, 0, 0, 0, 0, 0, 1000, 0, 0, 0, 1007, 0, 1034, 0, 1023, 0, 0, 0, 1029, 1027, 1033, 0, 0, 0,
  0, 0, 1041, 0, 0, 0, 1004, 0, 0, 0, 0, 0, 0, 0, 0, 1009, 1001, 1017, 1020, 1019, 0, 1002, 1015, 999, 0, 0, 0, 0, 998, 1010, 1024, 0,
  0, 1030, 0, 1011, 0, 0, 1022, 0, 0, 0, 0
]

def residues139 : Finset Nat := {0, 1, 2, 3, 6, 7, 8, 9, 12, 14, 16, 17, 19, 21, 22, 29, 30, 33, 35, 36, 38, 43, 44, 48, 51, 55, 59, 65, 71, 78, 82, 84, 86, 90, 91, 92, 98, 102, 111, 112, 113, 114, 115, 117, 118, 119, 124, 125, 126, 129, 131, 134}

def code139 (residue : Nat) : Nat := (codes139[residue]?).getD 0

def parts139 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code139 residue)

def choice139 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code139 residue)

theorem partition139_checked :
    (Finset.range 255) ⊆ (residues139).biUnion parts139 ∧
    (∀ residue ∈ residues139,
      parts139 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts139 residue, values index % 139 = residue) ∧
      (2 < (parts139 residue).card →
        choice139 residue ∈ Finset.range 5148 ∧
        labels (choice139 residue) = (139 : Int) ∧
        parts139 residue = masks (choice139 residue))) := by
  decide +kernel

theorem prime139_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 139 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (139 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 139 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 139 residues139 parts139
    (Finset.range 5148) masks labels partition139_checked.1
    (fun r hr => (partition139_checked.2 r hr).1)
    (fun r hr => (partition139_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition139_checked.2 r member).2.2 big
  exact ⟨choice139 r, allowed, label, exact_mask⟩

#print axioms partition139_checked
#print axioms prime139_captured

private def codes149 : Array Nat := #[
  0, 1074, 1092, 1052, 1047, 0, 1091, 0, 1049, 1042, 1064, 0, 0, 49743, 4098, 0, 0, 1043, 46146, 1056, 48715, 0, 1044, 0, 48509, 0, 0, 1072, 0, 0, 1045, 0,
  0, 51569, 52056, 1071, 0, 1059, 53609, 0, 44429, 47687, 0, 53084, 0, 1086, 1068, 46469, 1065, 0, 0, 1085, 0, 0, 1051, 63809, 45631, 0, 0, 1046, 1067, 1058, 0, 0,
  0, 0, 62789, 0, 48202, 0, 0, 1050, 46916, 50771, 1054, 45888, 1070, 1057, 1087, 0, 0, 1062, 0, 59729, 0, 0, 0, 0, 1069, 50000, 1083, 0, 0, 1053, 58709, 45118,
  0, 0, 1088, 0, 0, 1089, 4113, 50258, 1048, 0, 1075, 0, 1060, 4105, 0, 68909, 1061, 0, 1090, 1073, 4133, 0, 0, 4125, 0, 0, 51286, 0, 0, 4121, 0, 1082,
  0, 1063, 46659, 1055, 1076, 0, 0, 43409, 1066, 0, 0, 48972, 1081, 44603, 0, 1077, 0, 1084, 1078, 1080, 1079
]

def residues149 : Finset Nat := {1, 2, 3, 4, 6, 8, 9, 10, 13, 14, 17, 18, 19, 20, 22, 24, 27, 30, 33, 34, 35, 37, 38, 40, 41, 43, 45, 46, 47, 48, 51, 54, 55, 56, 59, 60, 61, 66, 68, 71, 72, 73, 74, 75, 76, 77, 78, 81, 83, 88, 89, 90, 93, 94, 95, 98, 101, 102, 103, 104, 106, 108, 109, 111, 112, 114, 115, 116, 119, 122, 125, 127, 129, 130, 131, 132, 135, 136, 139, 140, 141, 143, 145, 146, 147, 148}

def code149 (residue : Nat) : Nat := (codes149[residue]?).getD 0

def parts149 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code149 residue)

def choice149 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code149 residue)

theorem partition149_checked :
    (Finset.range 255) ⊆ (residues149).biUnion parts149 ∧
    (∀ residue ∈ residues149,
      parts149 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts149 residue, values index % 149 = residue) ∧
      (2 < (parts149 residue).card →
        choice149 residue ∈ Finset.range 5148 ∧
        labels (choice149 residue) = (149 : Int) ∧
        parts149 residue = masks (choice149 residue))) := by
  decide +kernel

theorem prime149_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 149 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (149 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 149 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 149 residues149 parts149
    (Finset.range 5148) masks labels partition149_checked.1
    (fun r hr => (partition149_checked.2 r hr).1)
    (fun r hr => (partition149_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition149_checked.2 r member).2.2 big
  exact ⟨choice149 r, allowed, label, exact_mask⟩

#print axioms partition149_checked
#print axioms prime149_captured

private def codes151 : Array Nat := #[
  0, 1147, 1098, 1136, 1133, 1109, 1146, 1120, 0, 1093, 0, 0, 0, 0, 1094, 0, 1106, 1095, 0, 0, 0, 1111, 1096, 0, 1142, 1132, 1115, 1137, 1130, 0, 4101, 0,
  1123, 1124, 1126, 1102, 1138, 1121, 37193, 0, 0, 0, 0, 1145, 0, 31073, 0, 1108, 0, 0, 0, 0, 1140, 1129, 0, 0, 0, 0, 1107, 1097, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1131, 36173, 0, 0, 0, 1118, 1141, 32093, 0, 0, 1139, 0, 0, 0, 1117, 0, 0, 0, 0, 0, 0, 0, 0, 1104, 0, 0, 0,
  0, 0, 40253, 0, 1099, 1116, 0, 0, 0, 41273, 1113, 1100, 0, 1103, 1110, 0, 1135, 0, 1144, 0, 0, 0, 0, 0, 0, 0, 1125, 1122, 0, 0, 1128, 0,
  0, 1127, 0, 0, 0, 0, 0, 0, 0, 1119, 0, 0, 1134, 0, 1112, 1105, 1114, 1101, 1143, 0, 0, 0, 0
]

def residues151 : Finset Nat := {1, 2, 3, 4, 5, 6, 7, 9, 14, 16, 17, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 43, 45, 47, 52, 53, 58, 59, 69, 70, 74, 75, 76, 79, 83, 92, 98, 100, 101, 105, 106, 107, 109, 110, 112, 114, 122, 123, 126, 129, 137, 140, 142, 143, 144, 145, 146}

def code151 (residue : Nat) : Nat := (codes151[residue]?).getD 0

def parts151 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code151 residue)

def choice151 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code151 residue)

theorem partition151_checked :
    (Finset.range 255) ⊆ (residues151).biUnion parts151 ∧
    (∀ residue ∈ residues151,
      parts151 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts151 residue, values index % 151 = residue) ∧
      (2 < (parts151 residue).card →
        choice151 residue ∈ Finset.range 5148 ∧
        labels (choice151 residue) = (151 : Int) ∧
        parts151 residue = masks (choice151 residue))) := by
  decide +kernel

theorem prime151_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 151 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (151 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 151 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 151 residues151 parts151
    (Finset.range 5148) masks labels partition151_checked.1
    (fun r hr => (partition151_checked.2 r hr).1)
    (fun r hr => (partition151_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition151_checked.2 r member).2.2 big
  exact ⟨choice151 r, allowed, label, exact_mask⟩

#print axioms partition151_checked
#print axioms prime151_captured

def primes : Finset Nat := {71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151}

theorem captured (prime : Nat) (member : prime ∈ primes) (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % prime = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (prime : Int) ∧
      (Finset.range 255).filter (fun index => values index % prime = residue) =
        masks choice := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with h71 | h73 | h79 | h83 | h89 | h97 | h101 | h103 | h107 | h109 | h113 | h127 | h131 | h137 | h139 | h149 | h151
  · subst prime
    exact prime71_captured residue large
  · subst prime
    exact prime73_captured residue large
  · subst prime
    exact prime79_captured residue large
  · subst prime
    exact prime83_captured residue large
  · subst prime
    exact prime89_captured residue large
  · subst prime
    exact prime97_captured residue large
  · subst prime
    exact prime101_captured residue large
  · subst prime
    exact prime103_captured residue large
  · subst prime
    exact prime107_captured residue large
  · subst prime
    exact prime109_captured residue large
  · subst prime
    exact prime113_captured residue large
  · subst prime
    exact prime127_captured residue large
  · subst prime
    exact prime131_captured residue large
  · subst prime
    exact prime137_captured residue large
  · subst prime
    exact prime139_captured residue large
  · subst prime
    exact prime149_captured residue large
  · subst prime
    exact prime151_captured residue large

#print axioms captured
end A154258.TenFactorSmallPrimeCapture001
