import FiniteResiduePartitions
import TenFactorSampleValues
import TenFactorSmallPrimeEncoding

namespace A154258.TenFactorSmallPrimeCapture003

open TenFactorSampleValues TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

private def codes251 : Array Nat := #[
  4339, 0, 4330, 4277, 4143, 4305, 0, 56073, 4268, 4097, 0, 22045, 0, 0, 4098, 1665, 4320, 4099, 0, 4301, 63612, 67568, 22532, 4321, 62298, 1663, 4213, 4219, 4134, 0, 32261, 34356,
  0, 0, 12054, 36407, 0, 25938, 4194, 0, 0, 1666, 55822, 4161, 4243, 0, 0, 28938, 4115, 4112, 4303, 31575, 4262, 47427, 4264, 4310, 4327, 4259, 4191, 35334, 0, 4226, 0, 1668,
  4317, 0, 0, 58502, 4295, 4121, 4130, 4225, 36176, 4267, 4200, 0, 40588, 0, 0, 0, 0, 4251, 4315, 4223, 4180, 54873, 4318, 4177, 4344, 0, 66233, 4325, 0, 4131, 1664, 4228,
  4311, 44588, 4272, 4159, 4271, 4136, 4350, 4285, 38669, 4314, 4197, 43328, 0, 0, 4204, 0, 31037, 0, 0, 0, 4113, 63967, 4142, 27680, 0, 4296, 0, 0, 66002, 4240, 4135, 0,
  0, 0, 0, 0, 42843, 59786, 0, 4347, 0, 53025, 0, 4316, 0, 62539, 4351, 0, 4215, 65133, 0, 17712, 4307, 4257, 63119, 4104, 34885, 4103, 39706, 0, 4147, 32791, 4244, 66757,
  0, 0, 68653, 0, 0, 0, 4233, 4195, 4152, 0, 4124, 4145, 0, 0, 0, 15146, 0, 56911, 4108, 4199, 4322, 4246, 0, 0, 4146, 4292, 0, 0, 1662, 0, 4150, 4169,
  49726, 4184, 38164, 0, 0, 4111, 4212, 4114, 28748, 0, 4263, 46229, 4270, 4288, 4261, 4132, 4286, 47773, 29774, 4332, 0, 4182, 4198, 0, 36922, 1669, 0, 4117, 37698, 54090, 4335, 49554,
  19513, 69058, 57500, 4190, 67276, 1667, 4189, 4155, 0, 0, 4284, 4312, 4126, 0, 4269, 4331, 4210, 4346, 4276, 14603, 0, 4283, 0, 39025, 51894, 4279, 64952
]

def residues251 : Finset Nat := {0, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 34, 35, 37, 38, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 76, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 112, 116, 117, 118, 119, 121, 124, 125, 126, 132, 133, 135, 137, 139, 141, 142, 144, 145, 147, 148, 149, 150, 151, 152, 153, 154, 156, 157, 158, 159, 162, 166, 167, 168, 170, 171, 175, 177, 178, 179, 180, 181, 184, 185, 188, 190, 191, 192, 193, 194, 197, 198, 199, 200, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 213, 214, 216, 217, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 234, 235, 236, 238, 239, 240, 241, 242, 243, 245, 247, 248, 249, 250}

def code251 (residue : Nat) : Nat := (codes251[residue]?).getD 0

def parts251 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code251 residue)

def choice251 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code251 residue)

theorem partition251_checked :
    (Finset.range 255) ⊆ (residues251).biUnion parts251 ∧
    (∀ residue ∈ residues251,
      parts251 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts251 residue, values index % 251 = residue) ∧
      (2 < (parts251 residue).card →
        choice251 residue ∈ Finset.range 5148 ∧
        labels (choice251 residue) = (251 : Int) ∧
        parts251 residue = masks (choice251 residue))) := by
  decide +kernel

theorem prime251_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 251 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (251 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 251 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 251 residues251 parts251
    (Finset.range 5148) masks labels partition251_checked.1
    (fun r hr => (partition251_checked.2 r hr).1)
    (fun r hr => (partition251_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition251_checked.2 r member).2.2 big
  exact ⟨choice251 r, allowed, label, exact_mask⟩

#print axioms partition251_checked
#print axioms prime251_captured

private def codes257 : Array Nat := #[
  0, 66057, 4336, 66543, 51617, 0, 4340, 0, 4347, 65025, 62476, 0, 57122, 0, 4098, 1674, 0, 67075, 45136, 0, 43096, 60182, 64516, 63242, 0, 40036, 0, 1678, 0, 0, 4101, 0,
  37996, 0, 0, 59162, 0, 41567, 42587, 0, 4346, 0, 0, 1671, 37742, 0, 0, 0, 1680, 61967, 57376, 0, 4185, 0, 38507, 0, 60797, 0, 0, 64262, 1683, 0, 0, 0,
  53042, 52637, 4133, 0, 0, 0, 63857, 0, 0, 0, 51002, 39016, 59927, 0, 61202, 0, 0, 0, 40802, 0, 0, 0, 55336, 0, 0, 0, 4165, 0, 0, 4351, 0, 39527,
  0, 0, 37487, 0, 43862, 0, 1679, 58142, 49982, 0, 1670, 0, 0, 0, 0, 4117, 50236, 4169, 67637, 0, 56717, 0, 0, 0, 67937, 56102, 40547, 0, 0, 43607, 41056, 35956,
  38762, 0, 0, 0, 0, 0, 0, 0, 57887, 4173, 0, 0, 0, 4129, 36722, 1689, 66917, 63496, 53657, 0, 0, 0, 0, 1676, 0, 64007, 55847, 1675, 0, 0, 0, 0,
  0, 0, 0, 0, 44627, 0, 0, 65897, 0, 0, 0, 58396, 0, 44116, 0, 0, 36467, 0, 0, 1681, 0, 54062, 0, 62987, 0, 0, 0, 4157, 0, 0, 42842, 57737,
  4113, 60947, 0, 0, 0, 1690, 49727, 0, 0, 4145, 0, 0, 0, 4181, 0, 1677, 52022, 1673, 0, 0, 39782, 0, 1682, 0, 0, 45902, 0, 0, 0, 0, 54827, 0,
  0, 0, 0, 0, 0, 0, 1685, 0, 0, 0, 50747, 1684, 53807, 0, 0, 4348, 46922, 0, 1672, 1691, 41822, 56867, 0, 51256, 48962, 45647, 0, 47176, 36976, 4109, 1686, 1687,
  1688
]

def residues257 : Finset Nat := {1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 17, 18, 20, 21, 22, 23, 25, 27, 30, 32, 35, 37, 38, 40, 43, 44, 48, 49, 50, 52, 54, 56, 59, 60, 64, 65, 66, 70, 74, 75, 76, 78, 82, 86, 90, 93, 95, 98, 100, 102, 103, 104, 106, 111, 112, 113, 114, 116, 120, 121, 122, 125, 126, 127, 128, 136, 137, 141, 142, 143, 144, 145, 146, 151, 153, 154, 155, 164, 167, 171, 173, 176, 179, 181, 183, 187, 190, 191, 192, 193, 197, 198, 201, 205, 207, 208, 209, 212, 214, 217, 222, 230, 234, 235, 236, 239, 240, 242, 243, 244, 245, 247, 248, 249, 251, 252, 253, 254, 255, 256}

def code257 (residue : Nat) : Nat := (codes257[residue]?).getD 0

def parts257 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code257 residue)

def choice257 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code257 residue)

theorem partition257_checked :
    (Finset.range 255) ⊆ (residues257).biUnion parts257 ∧
    (∀ residue ∈ residues257,
      parts257 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts257 residue, values index % 257 = residue) ∧
      (2 < (parts257 residue).card →
        choice257 residue ∈ Finset.range 5148 ∧
        labels (choice257 residue) = (257 : Int) ∧
        parts257 residue = masks (choice257 residue))) := by
  decide +kernel

theorem prime257_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 257 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (257 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 257 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 257 residues257 parts257
    (Finset.range 5148) masks labels partition257_checked.1
    (fun r hr => (partition257_checked.2 r hr).1)
    (fun r hr => (partition257_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition257_checked.2 r member).2.2 big
  exact ⟨choice257 r, allowed, label, exact_mask⟩

#print axioms partition257_checked
#print axioms prime257_captured

private def codes263 : Array Nat := #[
  0, 64116, 1729, 1728, 1722, 53665, 1727, 0, 0, 1692, 0, 0, 0, 42015, 4098, 57745, 0, 1693, 0, 1706, 0, 1726, 1694, 0, 0, 1712, 0, 0, 0, 1716, 13573, 0,
  60519, 0, 62060, 1715, 4177, 0, 1714, 0, 0, 0, 0, 62575, 0, 0, 0, 50752, 0, 0, 4121, 0, 52295, 4185, 0, 0, 55705, 0, 0, 1695, 0, 0, 0, 0,
  0, 0, 1705, 0, 1721, 0, 4193, 0, 0, 0, 0, 0, 54685, 61032, 40730, 55892, 0, 1708, 0, 0, 0, 45099, 0, 54094, 0, 47926, 0, 1711, 0, 0, 0, 0,
  0, 49982, 62845, 0, 4153, 4113, 4169, 48696, 1719, 1700, 0, 0, 0, 0, 0, 51625, 0, 0, 1717, 0, 46640, 0, 0, 0, 0, 0, 1709, 1699, 0, 45612, 0, 58765,
  44842, 0, 0, 0, 58463, 0, 0, 1720, 4181, 0, 0, 1697, 0, 0, 0, 50605, 57178, 0, 0, 41758, 66925, 0, 0, 1701, 0, 1696, 49724, 1710, 1718, 42528, 51780, 0,
  0, 43043, 0, 41500, 0, 0, 0, 0, 54351, 0, 0, 0, 0, 59234, 0, 1723, 0, 0, 0, 1713, 0, 1704, 0, 0, 0, 0, 0, 0, 1725, 0, 58976, 0,
  0, 42786, 1702, 0, 0, 61290, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1724, 0, 0, 0, 1703, 39702, 55379, 0, 0, 0, 0, 0, 0, 0, 56920, 46127,
  0, 0, 0, 57948, 0, 0, 51267, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4173, 0, 0, 0, 0, 52038, 44071, 0, 0, 0, 0, 1707, 61547, 0, 47155,
  0, 56407, 4105, 0, 0, 0, 1698
]

def residues263 : Finset Nat := {1, 2, 3, 4, 5, 6, 9, 13, 14, 15, 17, 19, 21, 22, 25, 29, 30, 32, 34, 35, 36, 38, 43, 47, 50, 52, 53, 56, 59, 66, 68, 70, 76, 77, 78, 79, 81, 85, 87, 89, 91, 97, 98, 100, 101, 102, 103, 104, 105, 111, 114, 116, 122, 123, 125, 127, 128, 132, 135, 136, 139, 143, 144, 147, 148, 151, 153, 154, 155, 156, 157, 158, 161, 163, 168, 173, 175, 179, 181, 188, 190, 193, 194, 197, 208, 212, 213, 214, 222, 223, 227, 230, 241, 246, 247, 252, 253, 255, 257, 258, 262}

def code263 (residue : Nat) : Nat := (codes263[residue]?).getD 0

def parts263 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code263 residue)

def choice263 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code263 residue)

theorem partition263_checked :
    (Finset.range 255) ⊆ (residues263).biUnion parts263 ∧
    (∀ residue ∈ residues263,
      parts263 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts263 residue, values index % 263 = residue) ∧
      (2 < (parts263 residue).card →
        choice263 residue ∈ Finset.range 5148 ∧
        labels (choice263 residue) = (263 : Int) ∧
        parts263 residue = masks (choice263 residue))) := by
  decide +kernel

theorem prime263_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 263 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (263 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 263 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 263 residues263 parts263
    (Finset.range 5148) masks labels partition263_checked.1
    (fun r hr => (partition263_checked.2 r hr).1)
    (fun r hr => (partition263_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition263_checked.2 r member).2.2 big
  exact ⟨choice263 r, allowed, label, exact_mask⟩

#print axioms partition263_checked
#print axioms prime263_captured

private def codes269 : Array Nat := #[
  0, 1757, 1756, 1755, 0, 0, 1758, 0, 0, 1730, 0, 4161, 4309, 0, 4098, 0, 0, 1731, 4245, 0, 0, 4117, 1732, 4121, 37495, 42595, 40044, 0, 47695, 0, 4101, 0,
  4145, 0, 4325, 0, 0, 1739, 4281, 0, 0, 0, 0, 1759, 1744, 1748, 0, 0, 0, 4109, 0, 0, 0, 0, 1753, 0, 4165, 41830, 0, 1733, 38249, 1754, 0, 1737,
  0, 0, 0, 0, 1747, 0, 0, 4293, 4225, 0, 0, 40810, 0, 0, 4253, 4333, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4313, 0, 0, 0, 0, 4113, 0,
  1749, 0, 4269, 1752, 0, 0, 0, 41064, 39024, 0, 0, 0, 0, 39535, 0, 0, 0, 0, 47950, 0, 1750, 41317, 0, 4141, 0, 4257, 0, 0, 40555, 0, 0, 0,
  0, 0, 0, 58915, 0, 1735, 4157, 4305, 1763, 0, 4220, 0, 0, 0, 0, 0, 0, 1742, 0, 0, 4205, 0, 4321, 0, 47485, 1734, 0, 46930, 0, 0, 0, 0,
  1745, 0, 0, 0, 0, 1746, 1740, 0, 0, 0, 36984, 4193, 0, 37750, 0, 4349, 0, 0, 0, 0, 4149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4129, 4209,
  0, 0, 1741, 0, 0, 4237, 4169, 0, 0, 1765, 0, 0, 0, 0, 42084, 0, 36475, 46473, 43615, 0, 1738, 4297, 0, 1766, 0, 0, 0, 0, 0, 0, 0, 0,
  38004, 39790, 46675, 0, 0, 0, 0, 4181, 1764, 0, 0, 4137, 0, 4317, 0, 0, 0, 47184, 0, 1743, 1736, 1751, 4341, 43870, 4345, 0, 0, 4217, 46164, 0, 0, 0,
  0, 4153, 56585, 0, 44124, 0, 0, 1760, 0, 0, 1761, 1762, 45144
]

def residues269 : Finset Nat := {1, 2, 3, 6, 9, 11, 12, 14, 17, 18, 21, 22, 23, 24, 25, 26, 28, 30, 32, 34, 37, 38, 43, 44, 45, 49, 54, 56, 57, 59, 60, 61, 63, 68, 71, 72, 75, 78, 79, 89, 94, 96, 98, 99, 103, 104, 109, 114, 116, 117, 119, 121, 124, 131, 133, 134, 135, 136, 138, 145, 148, 150, 152, 153, 155, 160, 165, 166, 170, 171, 173, 175, 180, 190, 191, 194, 197, 198, 201, 206, 208, 209, 210, 212, 213, 215, 224, 225, 226, 231, 232, 235, 237, 241, 243, 244, 245, 246, 247, 248, 251, 252, 257, 258, 260, 263, 266, 267, 268}

def code269 (residue : Nat) : Nat := (codes269[residue]?).getD 0

def parts269 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code269 residue)

def choice269 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code269 residue)

theorem partition269_checked :
    (Finset.range 255) ⊆ (residues269).biUnion parts269 ∧
    (∀ residue ∈ residues269,
      parts269 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts269 residue, values index % 269 = residue) ∧
      (2 < (parts269 residue).card →
        choice269 residue ∈ Finset.range 5148 ∧
        labels (choice269 residue) = (269 : Int) ∧
        parts269 residue = masks (choice269 residue))) := by
  decide +kernel

theorem prime269_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 269 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (269 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 269 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 269 residues269 parts269
    (Finset.range 5148) masks labels partition269_checked.1
    (fun r hr => (partition269_checked.2 r hr).1)
    (fun r hr => (partition269_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition269_checked.2 r member).2.2 big
  exact ⟨choice269 r, allowed, label, exact_mask⟩

#print axioms partition269_checked
#print axioms prime269_captured

private def codes271 : Array Nat := #[
  4141, 0, 0, 0, 51786, 0, 43880, 4177, 0, 4097, 0, 1785, 0, 0, 4098, 4109, 0, 4099, 0, 0, 4113, 0, 1767, 0, 57140, 41840, 0, 0, 0, 0, 25861, 0,
  0, 0, 67953, 60813, 0, 56733, 0, 63006, 0, 1776, 0, 67595, 37760, 0, 61986, 66320, 0, 0, 0, 45155, 0, 4157, 0, 61833, 50000, 39800, 50766, 1768, 0, 49235, 0, 0,
  0, 0, 4117, 61220, 66066, 51633, 53673, 66575, 0, 64535, 0, 0, 52295, 51275, 0, 63515, 0, 47960, 0, 0, 0, 4193, 0, 0, 4173, 0, 4137, 0, 4121, 0, 0, 0,
  0, 0, 48726, 0, 0, 58926, 0, 0, 55100, 0, 64026, 0, 65913, 43115, 0, 0, 0, 53826, 0, 0, 0, 0, 0, 4226, 0, 55713, 59435, 54846, 0, 0, 54080, 0,
  1777, 63260, 0, 68360, 0, 46940, 62853, 0, 65300, 58415, 0, 0, 0, 0, 4149, 4201, 0, 0, 0, 0, 0, 0, 0, 0, 64893, 1769, 60455, 0, 0, 0, 66933, 1770,
  67340, 56886, 39035, 0, 59180, 0, 0, 0, 67086, 42095, 0, 0, 0, 0, 44900, 1783, 0, 0, 0, 0, 0, 0, 47706, 0, 57395, 0, 56375, 40055, 0, 4145, 0, 55355,
  62240, 0, 0, 0, 1778, 1782, 0, 0, 59946, 0, 44646, 52653, 0, 46686, 0, 4153, 1772, 1775, 0, 0, 0, 1779, 0, 1780, 0, 0, 1781, 1773, 0, 0, 0, 4197,
  0, 51020, 0, 4125, 0, 0, 4169, 1784, 0, 48980, 0, 40566, 54693, 0, 68106, 0, 0, 64280, 0, 0, 0, 40820, 0, 0, 45666, 0, 4165, 65046, 0, 39546, 0, 1774,
  0, 1771, 4105, 53060, 0, 0, 38526, 54335, 0, 0, 0, 0, 0, 0, 4185
]

def residues271 : Finset Nat := {0, 4, 6, 7, 9, 11, 14, 15, 17, 20, 22, 24, 25, 30, 34, 35, 37, 39, 41, 43, 44, 46, 47, 51, 53, 55, 56, 57, 58, 59, 61, 66, 67, 68, 69, 70, 71, 73, 76, 77, 79, 81, 85, 88, 90, 92, 98, 101, 104, 106, 108, 109, 113, 119, 121, 122, 123, 126, 128, 129, 131, 133, 134, 136, 137, 142, 143, 152, 153, 154, 158, 159, 160, 161, 162, 164, 168, 169, 174, 175, 182, 184, 186, 187, 189, 191, 192, 196, 197, 200, 202, 203, 205, 207, 208, 209, 213, 215, 218, 219, 223, 225, 227, 230, 231, 233, 235, 236, 238, 241, 245, 248, 250, 251, 253, 255, 257, 258, 259, 262, 263, 270}

def code271 (residue : Nat) : Nat := (codes271[residue]?).getD 0

def parts271 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code271 residue)

def choice271 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code271 residue)

theorem partition271_checked :
    (Finset.range 255) ⊆ (residues271).biUnion parts271 ∧
    (∀ residue ∈ residues271,
      parts271 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts271 residue, values index % 271 = residue) ∧
      (2 < (parts271 residue).card →
        choice271 residue ∈ Finset.range 5148 ∧
        labels (choice271 residue) = (271 : Int) ∧
        parts271 residue = masks (choice271 residue))) := by
  decide +kernel

theorem prime271_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 271 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (271 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 271 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 271 residues271 parts271
    (Finset.range 5148) masks labels partition271_checked.1
    (fun r hr => (partition271_checked.2 r hr).1)
    (fun r hr => (partition271_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition271_checked.2 r member).2.2 big
  exact ⟨choice271 r, allowed, label, exact_mask⟩

#print axioms partition271_checked
#print axioms prime271_captured

private def codes277 : Array Nat := #[
  0, 0, 0, 0, 4108, 4133, 0, 65373, 16936, 9217, 4259, 4194, 4119, 0, 47362, 4145, 42891, 1786, 39963, 4338, 4222, 0, 4100, 34375, 0, 68054, 0, 4127, 4234, 4203, 4101, 39182,
  64629, 4156, 4140, 0, 0, 0, 0, 68717, 4238, 4217, 4174, 0, 0, 4298, 4207, 4317, 4343, 0, 0, 4337, 4271, 28178, 61497, 4324, 4206, 54084, 4144, 4102, 0, 4315, 4306, 0,
  0, 4351, 4225, 27712, 1794, 0, 4232, 56385, 0, 0, 0, 0, 4138, 10773, 4316, 4125, 0, 4264, 0, 4151, 4208, 0, 48540, 4111, 58706, 0, 4191, 4311, 61846, 41315, 4254, 4223,
  0, 0, 4159, 0, 40726, 4162, 4132, 4314, 4186, 0, 1791, 4180, 4176, 26406, 0, 0, 0, 4328, 0, 0, 0, 0, 4327, 0, 4204, 0, 0, 4113, 4288, 4104, 4228, 0,
  4340, 0, 41874, 0, 4262, 4250, 0, 4154, 4168, 0, 0, 4260, 0, 0, 4339, 0, 4221, 30781, 0, 0, 43387, 4155, 37467, 0, 4290, 30215, 0, 0, 4267, 4273, 46419, 15905,
  0, 0, 0, 1788, 26671, 4182, 45723, 31052, 4319, 0, 0, 4148, 0, 55749, 4128, 4318, 4347, 4303, 4270, 67777, 4231, 0, 0, 4216, 4171, 4227, 4126, 0, 0, 4197, 55309, 4199,
  4349, 0, 1792, 4230, 4193, 0, 0, 4131, 4307, 4323, 4218, 63916, 4210, 4229, 4115, 0, 4313, 0, 68177, 0, 4166, 45205, 0, 26904, 1789, 0, 4287, 64096, 69130, 0, 4139, 4135,
  4299, 0, 0, 4253, 0, 4158, 0, 0, 4112, 0, 49999, 4248, 0, 0, 4163, 4277, 4220, 0, 4202, 63049, 4342, 4147, 4295, 0, 0, 0, 67032, 0, 4124, 4211, 4181, 52903,
  0, 4272, 1787, 4308, 50187, 0, 4240, 4266, 0, 57397, 33124, 4224, 57020, 64482, 4150, 52662, 0, 4294, 1790, 51897, 1793
]

def residues277 : Finset Nat := {4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 39, 40, 41, 42, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 65, 66, 67, 68, 70, 71, 76, 77, 78, 79, 81, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 98, 100, 101, 102, 103, 104, 106, 107, 108, 109, 113, 118, 120, 123, 124, 125, 126, 128, 130, 132, 133, 135, 136, 139, 142, 144, 145, 148, 149, 150, 152, 153, 156, 157, 158, 159, 163, 164, 165, 166, 167, 168, 171, 173, 174, 175, 176, 177, 178, 179, 180, 183, 184, 185, 186, 189, 190, 191, 192, 194, 195, 196, 199, 200, 201, 202, 203, 204, 205, 206, 208, 210, 212, 213, 215, 216, 218, 219, 220, 222, 223, 224, 227, 229, 232, 234, 235, 238, 239, 240, 242, 243, 244, 245, 246, 250, 252, 253, 254, 255, 257, 258, 259, 260, 262, 263, 265, 266, 267, 268, 269, 270, 271, 273, 274, 275, 276}

def code277 (residue : Nat) : Nat := (codes277[residue]?).getD 0

def parts277 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code277 residue)

def choice277 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code277 residue)

theorem partition277_checked :
    (Finset.range 255) ⊆ (residues277).biUnion parts277 ∧
    (∀ residue ∈ residues277,
      parts277 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts277 residue, values index % 277 = residue) ∧
      (2 < (parts277 residue).card →
        choice277 residue ∈ Finset.range 5148 ∧
        labels (choice277 residue) = (277 : Int) ∧
        parts277 residue = masks (choice277 residue))) := by
  decide +kernel

theorem prime277_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 277 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (277 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 277 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 277 residues277 parts277
    (Finset.range 5148) masks labels partition277_checked.1
    (fun r hr => (partition277_checked.2 r hr).1)
    (fun r hr => (partition277_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition277_checked.2 r member).2.2 big
  exact ⟨choice277 r, allowed, label, exact_mask⟩

#print axioms partition277_checked
#print axioms prime277_captured

private def codes281 : Array Nat := #[
  0, 1828, 1829, 1827, 0, 0, 1826, 0, 0, 1795, 0, 0, 0, 0, 1796, 0, 1821, 1797, 0, 1818, 0, 0, 1798, 0, 0, 0, 0, 0, 0, 0, 4101, 0,
  0, 0, 0, 0, 0, 0, 1825, 0, 1807, 0, 0, 1824, 0, 0, 0, 0, 1815, 0, 0, 1810, 0, 0, 1809, 1812, 0, 0, 0, 1799, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1819, 0, 0, 0, 0, 0, 0, 0, 0, 1831, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1830, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1822, 0, 1823, 0, 0, 0, 0, 0, 0, 1801, 0, 0, 0, 0, 1806, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1800, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1805, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1816, 0, 0, 0, 0, 0, 1803, 0, 1832, 0, 0, 0, 0, 0, 0, 1820, 1808, 0, 0, 1813, 1814, 1811,
  1804, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1802, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1817, 0
]

def residues281 : Finset Nat := {1, 2, 3, 6, 9, 14, 16, 17, 19, 22, 30, 38, 40, 43, 48, 51, 54, 55, 59, 71, 80, 98, 112, 114, 121, 126, 153, 181, 202, 208, 210, 217, 218, 221, 222, 223, 224, 258, 279}

def code281 (residue : Nat) : Nat := (codes281[residue]?).getD 0

def parts281 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code281 residue)

def choice281 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code281 residue)

theorem partition281_checked :
    (Finset.range 255) ⊆ (residues281).biUnion parts281 ∧
    (∀ residue ∈ residues281,
      parts281 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts281 residue, values index % 281 = residue) ∧
      (2 < (parts281 residue).card →
        choice281 residue ∈ Finset.range 5148 ∧
        labels (choice281 residue) = (281 : Int) ∧
        parts281 residue = masks (choice281 residue))) := by
  decide +kernel

theorem prime281_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 281 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (281 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 281 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 281 residues281 parts281
    (Finset.range 5148) masks labels partition281_checked.1
    (fun r hr => (partition281_checked.2 r hr).1)
    (fun r hr => (partition281_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition281_checked.2 r member).2.2 big
  exact ⟨choice281 r, allowed, label, exact_mask⟩

#print axioms partition281_checked
#print axioms prime281_captured

private def codes283 : Array Nat := #[
  50760, 4351, 4350, 4348, 0, 58155, 0, 4325, 0, 1833, 0, 4125, 4177, 4229, 4098, 4169, 54330, 4099, 56370, 0, 0, 0, 68100, 0, 0, 0, 4313, 36113, 62235, 0, 4101, 0,
  0, 0, 4181, 0, 4213, 0, 55860, 0, 0, 40815, 40281, 48720, 0, 0, 4297, 0, 57900, 0, 0, 0, 45660, 1855, 0, 1846, 0, 60960, 1854, 67590, 4333, 4277, 48210, 4265,
  0, 48975, 0, 0, 0, 0, 0, 4293, 4141, 41580, 0, 0, 51629, 0, 0, 64530, 0, 0, 0, 4193, 39030, 0, 59430, 43620, 1849, 0, 1842, 0, 39795, 0, 4109, 0,
  4249, 1850, 0, 43875, 0, 10517, 0, 0, 0, 1840, 0, 0, 4289, 63510, 4349, 52035, 1848, 0, 4217, 0, 0, 0, 0, 1834, 42855, 1838, 0, 0, 0, 0, 51015, 46170,
  0, 0, 0, 1836, 0, 41070, 46680, 0, 0, 0, 0, 0, 0, 57390, 60195, 4305, 0, 1851, 0, 53820, 4189, 0, 0, 65295, 0, 67335, 49230, 50250, 38010, 0, 0, 4345,
  60450, 0, 4161, 51780, 43110, 0, 53055, 52641, 52290, 0, 0, 0, 0, 4133, 4173, 58920, 0, 1839, 0, 0, 0, 4273, 0, 4301, 49995, 36990, 0, 4137, 61980, 1837, 0, 55350,
  1852, 0, 0, 0, 0, 4341, 42600, 0, 0, 4261, 66570, 0, 63255, 0, 1835, 0, 1843, 0, 0, 38520, 0, 0, 0, 0, 1844, 4223, 0, 0, 0, 0, 63000, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 4153, 0, 0, 0, 0, 4201, 0, 44895, 4329, 0, 0, 0, 44640, 0, 0, 0, 58410, 45915, 1845, 0, 0, 0, 0, 61470,
  64275, 0, 4105, 1853, 0, 0, 0, 0, 59940, 0, 65040, 0, 4145, 0, 0, 0, 0, 1847, 0, 1841, 0, 0, 54840, 0, 0, 0, 4337
]

def residues283 : Finset Nat := {0, 1, 2, 3, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 22, 26, 27, 28, 30, 34, 36, 38, 41, 42, 43, 46, 48, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 65, 71, 72, 73, 76, 79, 83, 84, 86, 87, 88, 90, 92, 94, 96, 97, 99, 101, 105, 108, 109, 110, 111, 112, 114, 119, 120, 121, 126, 127, 131, 133, 134, 141, 142, 143, 145, 147, 148, 151, 153, 154, 155, 156, 159, 160, 162, 163, 164, 166, 167, 168, 173, 174, 175, 177, 181, 183, 184, 185, 187, 188, 189, 191, 192, 197, 198, 201, 202, 204, 206, 208, 211, 216, 217, 222, 232, 237, 239, 240, 244, 248, 249, 250, 255, 256, 258, 259, 264, 266, 268, 273, 275, 278, 282}

def code283 (residue : Nat) : Nat := (codes283[residue]?).getD 0

def parts283 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code283 residue)

def choice283 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code283 residue)

theorem partition283_checked :
    (Finset.range 255) ⊆ (residues283).biUnion parts283 ∧
    (∀ residue ∈ residues283,
      parts283 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts283 residue, values index % 283 = residue) ∧
      (2 < (parts283 residue).card →
        choice283 residue ∈ Finset.range 5148 ∧
        labels (choice283 residue) = (283 : Int) ∧
        parts283 residue = masks (choice283 residue))) := by
  decide +kernel

theorem prime283_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 283 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (283 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 283 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 283 residues283 parts283
    (Finset.range 5148) masks labels partition283_checked.1
    (fun r hr => (partition283_checked.2 r hr).1)
    (fun r hr => (partition283_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition283_checked.2 r member).2.2 big
  exact ⟨choice283 r, allowed, label, exact_mask⟩

#print axioms partition283_checked
#print axioms prime283_captured

private def codes293 : Array Nat := #[
  0, 0, 0, 0, 4115, 4254, 4158, 0, 0, 27137, 0, 36457, 0, 51252, 1856, 1861, 4227, 41987, 0, 4167, 37493, 0, 4100, 0, 4346, 4318, 4228, 47633, 4206, 4219, 4101, 43109,
  0, 4179, 4350, 1865, 4132, 4169, 0, 4260, 0, 0, 59825, 0, 0, 0, 4224, 4276, 0, 4142, 4275, 4263, 0, 0, 0, 4120, 0, 4210, 4152, 4102, 0, 0, 4208, 66965,
  4230, 4147, 1863, 4133, 61484, 62885, 4166, 4181, 4183, 4195, 4322, 60033, 4271, 4143, 0, 0, 4239, 0, 0, 0, 4246, 0, 4161, 4347, 4236, 0, 0, 0, 0, 4278, 0, 0,
  0, 0, 0, 62555, 4282, 49680, 0, 0, 14105, 60279, 0, 0, 4138, 66568, 0, 33577, 0, 4342, 0, 4110, 36619, 0, 0, 4304, 0, 4302, 4312, 0, 64723, 0, 0, 34415,
  1862, 0, 0, 4251, 31506, 0, 26946, 1859, 4335, 38943, 4174, 0, 56236, 0, 0, 63113, 23356, 1858, 35178, 4173, 64029, 0, 19746, 4250, 0, 4103, 4267, 0, 4323, 4139, 69429, 4205,
  0, 4310, 0, 0, 4231, 1857, 0, 0, 0, 14351, 4218, 4116, 4106, 0, 4108, 4190, 0, 4303, 4306, 4284, 4146, 4242, 64925, 0, 56368, 4334, 45906, 0, 4119, 1860, 34919, 4172,
  4308, 0, 4128, 4256, 0, 0, 4160, 0, 0, 0, 0, 4194, 4180, 0, 21303, 4229, 4220, 0, 0, 0, 0, 0, 0, 0, 4339, 0, 21782, 4126, 0, 4175, 47217, 4184,
  45601, 65564, 1864, 4109, 4343, 0, 50993, 0, 0, 4247, 55888, 4348, 0, 4191, 4316, 4170, 4252, 0, 0, 0, 4338, 39520, 0, 0, 4204, 0, 4286, 4117, 4238, 0, 0, 4272,
  4221, 4328, 13065, 4154, 0, 0, 41825, 0, 4198, 0, 58805, 0, 48666, 4150, 0, 4296, 0, 4177, 4212, 0, 4287, 0, 4153, 55745, 4344, 0, 27976, 4240, 4295, 0, 4188, 4288,
  4182, 59323, 54978, 54724, 4291
]

def residues293 : Finset Nat := {4, 5, 6, 9, 11, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 39, 42, 46, 47, 49, 50, 51, 55, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 84, 86, 87, 88, 93, 99, 100, 101, 104, 105, 108, 109, 111, 113, 115, 116, 119, 121, 122, 124, 127, 128, 131, 132, 134, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 150, 151, 153, 154, 156, 157, 158, 159, 161, 164, 165, 169, 170, 171, 172, 174, 175, 177, 178, 179, 180, 181, 182, 184, 185, 186, 188, 189, 190, 191, 192, 194, 195, 198, 203, 204, 206, 207, 208, 216, 218, 219, 221, 222, 223, 224, 225, 226, 227, 228, 230, 233, 234, 235, 237, 238, 239, 240, 244, 245, 248, 250, 251, 252, 255, 256, 257, 258, 259, 262, 264, 266, 268, 269, 271, 273, 274, 276, 278, 279, 280, 282, 283, 284, 286, 287, 288, 289, 290, 291, 292}

def code293 (residue : Nat) : Nat := (codes293[residue]?).getD 0

def parts293 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code293 residue)

def choice293 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code293 residue)

theorem partition293_checked :
    (Finset.range 255) ⊆ (residues293).biUnion parts293 ∧
    (∀ residue ∈ residues293,
      parts293 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts293 residue, values index % 293 = residue) ∧
      (2 < (parts293 residue).card →
        choice293 residue ∈ Finset.range 5148 ∧
        labels (choice293 residue) = (293 : Int) ∧
        parts293 residue = masks (choice293 residue))) := by
  decide +kernel

theorem prime293_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 293 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (293 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 293 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 293 residues293 parts293
    (Finset.range 5148) masks labels partition293_checked.1
    (fun r hr => (partition293_checked.2 r hr).1)
    (fun r hr => (partition293_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition293_checked.2 r member).2.2 big
  exact ⟨choice293 r, allowed, label, exact_mask⟩

#print axioms partition293_checked
#print axioms prime293_captured

private def codes307 : Array Nat := #[
  0, 1918, 1919, 1917, 0, 0, 1916, 0, 0, 1866, 0, 0, 0, 0, 1867, 0, 0, 1868, 0, 0, 1882, 0, 1869, 0, 1900, 0, 0, 0, 0, 0, 4101, 0,
  0, 0, 0, 0, 0, 0, 1920, 0, 0, 0, 0, 1914, 0, 1906, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1880, 0, 0, 1870, 1921, 1908, 1884, 0,
  0, 0, 0, 1879, 0, 0, 0, 1885, 0, 0, 0, 0, 0, 0, 0, 1886, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1901, 0, 0, 0, 0, 1872,
  0, 0, 1915, 0, 1897, 0, 0, 0, 0, 1923, 0, 0, 27989, 0, 0, 0, 0, 0, 1913, 0, 1889, 0, 1909, 1894, 1892, 1891, 0, 0, 0, 0, 1898, 0,
  0, 1922, 1874, 0, 1883, 0, 0, 0, 0, 0, 0, 0, 1877, 0, 0, 0, 0, 1876, 0, 1888, 0, 0, 0, 0, 0, 1871, 0, 0, 1907, 0, 0, 0,
  0, 0, 0, 0, 0, 1911, 0, 0, 1887, 0, 0, 0, 0, 0, 0, 0, 1895, 0, 0, 1896, 0, 0, 1890, 1893, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1903, 1910, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1912, 0, 1881, 29009, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1873, 0, 0, 1904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1878, 0, 0, 1899, 0, 0, 0, 0, 0, 0, 0, 1905, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1875, 0, 1902, 0, 0, 0, 0, 0, 0, 0
]

def residues307 : Finset Nat := {1, 2, 3, 6, 9, 14, 17, 20, 22, 24, 30, 38, 43, 45, 56, 59, 60, 61, 62, 67, 71, 79, 90, 95, 98, 100, 105, 108, 114, 116, 118, 119, 120, 121, 126, 129, 130, 132, 140, 145, 147, 153, 156, 165, 168, 176, 179, 182, 183, 195, 196, 231, 233, 234, 258, 261, 273, 276, 284, 297, 299}

def code307 (residue : Nat) : Nat := (codes307[residue]?).getD 0

def parts307 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code307 residue)

def choice307 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code307 residue)

theorem partition307_checked :
    (Finset.range 255) ⊆ (residues307).biUnion parts307 ∧
    (∀ residue ∈ residues307,
      parts307 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts307 residue, values index % 307 = residue) ∧
      (2 < (parts307 residue).card →
        choice307 residue ∈ Finset.range 5148 ∧
        labels (choice307 residue) = (307 : Int) ∧
        parts307 residue = masks (choice307 residue))) := by
  decide +kernel

theorem prime307_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 307 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (307 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 307 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 307 residues307 parts307
    (Finset.range 5148) masks labels partition307_checked.1
    (fun r hr => (partition307_checked.2 r hr).1)
    (fun r hr => (partition307_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition307_checked.2 r member).2.2 big
  exact ⟨choice307 r, allowed, label, exact_mask⟩

#print axioms partition307_checked
#print axioms prime307_captured

private def codes311 : Array Nat := #[
  0, 0, 0, 4177, 4171, 0, 0, 4318, 0, 4097, 4139, 4336, 0, 4190, 4098, 0, 0, 4099, 26965, 4277, 0, 0, 29444, 4289, 4215, 4351, 4347, 0, 59213, 0, 1924, 51768,
  14616, 43581, 0, 0, 4286, 69107, 4334, 53420, 0, 0, 4329, 0, 4326, 4261, 4182, 0, 0, 4294, 4231, 1933, 69260, 13836, 4174, 4222, 0, 0, 4148, 4102, 4179, 4176, 0, 0,
  4302, 1928, 4304, 28948, 4270, 56127, 4200, 0, 0, 4149, 4249, 4273, 40540, 0, 4237, 4269, 0, 0, 4235, 0, 4158, 58273, 4209, 0, 4144, 4205, 4262, 4104, 50026, 0, 4292, 4170,
  62879, 0, 0, 0, 4196, 0, 0, 4276, 0, 0, 55425, 44101, 0, 67910, 4153, 47411, 49322, 4122, 0, 4313, 60263, 0, 45066, 66198, 0, 0, 0, 0, 4343, 46912, 4247, 0,
  67775, 4348, 62279, 0, 0, 0, 0, 4151, 0, 4240, 0, 1932, 4206, 0, 0, 4260, 4316, 0, 0, 0, 54640, 0, 4155, 4251, 0, 4103, 0, 0, 0, 0, 4245, 0,
  4228, 62665, 0, 4271, 0, 0, 0, 4163, 35609, 0, 0, 4274, 4254, 0, 4239, 0, 4328, 0, 0, 4114, 0, 1929, 4131, 28711, 0, 4232, 61304, 4136, 0, 4233, 4124, 0,
  39470, 4223, 0, 1930, 0, 0, 4169, 34415, 4332, 0, 4314, 0, 4227, 4183, 4229, 34062, 4203, 0, 0, 4283, 0, 0, 0, 4224, 4310, 4187, 0, 50796, 4113, 60794, 0, 4335,
  4118, 0, 4172, 62073, 0, 4244, 0, 0, 0, 4253, 0, 54162, 0, 0, 0, 0, 0, 4279, 61524, 4210, 0, 4175, 67306, 4178, 0, 4112, 4303, 4300, 0, 4331, 4301, 4111,
  45601, 4306, 1925, 41762, 33880, 4248, 4186, 11797, 0, 1926, 0, 4154, 4109, 0, 0, 0, 33631, 4146, 4140, 51554, 4141, 0, 38501, 4145, 1931, 4220, 0, 4168, 0, 4132, 1927, 4264,
  0, 4284, 41235, 0, 13591, 0, 0, 0, 0, 0, 53853, 0, 4143, 4340, 0, 0, 4162, 0, 0, 4308, 0, 4123, 0
]

def residues311 : Finset Nat := {3, 4, 7, 9, 10, 11, 13, 14, 17, 18, 19, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 36, 37, 38, 39, 42, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 78, 79, 82, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 100, 103, 106, 107, 109, 110, 111, 112, 113, 115, 116, 118, 119, 124, 125, 126, 128, 129, 130, 135, 137, 139, 140, 143, 144, 148, 150, 151, 153, 158, 160, 161, 163, 167, 168, 171, 172, 174, 176, 179, 181, 182, 183, 185, 186, 187, 189, 190, 192, 193, 195, 198, 199, 200, 202, 204, 205, 206, 207, 208, 211, 215, 216, 217, 219, 220, 221, 223, 224, 226, 227, 229, 233, 235, 241, 242, 243, 245, 246, 247, 249, 250, 251, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 265, 267, 268, 272, 273, 274, 275, 276, 278, 279, 280, 281, 283, 285, 286, 287, 289, 290, 292, 298, 300, 301, 304, 307, 309}

def code311 (residue : Nat) : Nat := (codes311[residue]?).getD 0

def parts311 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code311 residue)

def choice311 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code311 residue)

theorem partition311_checked :
    (Finset.range 255) ⊆ (residues311).biUnion parts311 ∧
    (∀ residue ∈ residues311,
      parts311 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts311 residue, values index % 311 = residue) ∧
      (2 < (parts311 residue).card →
        choice311 residue ∈ Finset.range 5148 ∧
        labels (choice311 residue) = (311 : Int) ∧
        parts311 residue = masks (choice311 residue))) := by
  decide +kernel

theorem prime311_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 311 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (311 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 311 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 311 residues311 parts311
    (Finset.range 5148) masks labels partition311_checked.1
    (fun r hr => (partition311_checked.2 r hr).1)
    (fun r hr => (partition311_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition311_checked.2 r member).2.2 big
  exact ⟨choice311 r, allowed, label, exact_mask⟩

#print axioms partition311_checked
#print axioms prime311_captured

private def codes313 : Array Nat := #[
  0, 1941, 4283, 52922, 0, 37434, 53173, 48908, 0, 1934, 4269, 4149, 0, 0, 4098, 0, 4296, 53251, 0, 0, 33863, 0, 50948, 4348, 0, 0, 42788, 0, 4350, 4337, 1935, 1944,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42023, 68546, 0, 47888, 4338, 0, 38454, 0, 36414, 0, 46103, 0, 0, 0, 4189, 0, 1950, 1936, 0, 4320, 0, 0,
  4316, 0, 0, 0, 4289, 0, 0, 32588, 0, 28508, 0, 0, 0, 44828, 4249, 0, 0, 67465, 0, 30997, 0, 0, 0, 1940, 0, 49928, 1951, 0, 45083, 0, 0, 0,
  4349, 32334, 0, 0, 0, 33608, 0, 0, 4346, 4293, 0, 29528, 0, 0, 0, 0, 1938, 0, 4291, 4181, 4331, 4225, 32843, 4323, 0, 0, 0, 0, 0, 4330, 1946, 29274,
  0, 0, 38963, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44574, 43554, 0, 4326, 0, 0, 0, 4253, 0, 0, 0, 66673, 1937, 4193, 0, 0, 0, 1954, 0,
  59591, 43043, 39983, 38708, 4137, 0, 0, 0, 4173, 46868, 0, 66449, 65469, 0, 34628, 4145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 45848, 0, 0, 0,
  29783, 0, 1942, 0, 0, 45594, 0, 4298, 0, 4315, 0, 4325, 1949, 31314, 0, 0, 0, 41768, 4273, 0, 4261, 0, 0, 4313, 0, 0, 1953, 4281, 0, 4332, 35648, 0,
  4314, 39474, 1943, 0, 0, 0, 0, 0, 42534, 0, 1945, 0, 1955, 0, 0, 0, 4109, 0, 0, 0, 4321, 0, 31568, 0, 0, 1939, 34883, 4169, 48143, 0, 1948, 0,
  0, 4237, 28169, 0, 0, 1952, 0, 0, 0, 4297, 0, 43808, 4322, 0, 1947, 4344, 0, 4165, 34374, 4301, 28763, 4177, 4333, 4221, 30548, 33354, 4336, 46614, 0, 40748, 0, 4342,
  4329, 4161, 41003, 59049, 37943, 0, 0, 0, 4300, 4292, 0, 0, 0, 0, 0, 0, 4308, 0, 4318, 58830, 0, 4245, 58319, 58065, 4304
]

def residues313 : Finset Nat := {1, 2, 3, 5, 6, 7, 9, 10, 11, 14, 16, 17, 20, 22, 23, 26, 28, 29, 30, 31, 42, 43, 45, 46, 48, 50, 52, 56, 58, 59, 61, 64, 68, 71, 73, 77, 78, 81, 83, 87, 89, 90, 92, 96, 97, 101, 104, 105, 107, 112, 114, 115, 116, 117, 118, 119, 125, 126, 127, 130, 141, 142, 144, 148, 152, 153, 154, 158, 160, 161, 162, 163, 164, 168, 169, 171, 172, 174, 175, 188, 192, 194, 197, 199, 201, 203, 204, 205, 209, 210, 212, 215, 218, 219, 221, 222, 224, 225, 226, 232, 234, 236, 240, 244, 246, 249, 250, 251, 252, 254, 257, 258, 261, 265, 267, 268, 270, 271, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 285, 287, 288, 289, 290, 291, 292, 296, 297, 304, 306, 307, 309, 310, 311, 312}

def code313 (residue : Nat) : Nat := (codes313[residue]?).getD 0

def parts313 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code313 residue)

def choice313 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code313 residue)

theorem partition313_checked :
    (Finset.range 255) ⊆ (residues313).biUnion parts313 ∧
    (∀ residue ∈ residues313,
      parts313 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts313 residue, values index % 313 = residue) ∧
      (2 < (parts313 residue).card →
        choice313 residue ∈ Finset.range 5148 ∧
        labels (choice313 residue) = (313 : Int) ∧
        parts313 residue = masks (choice313 residue))) := by
  decide +kernel

theorem prime313_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 313 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (313 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 313 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 313 residues313 parts313
    (Finset.range 5148) masks labels partition313_checked.1
    (fun r hr => (partition313_checked.2 r hr).1)
    (fun r hr => (partition313_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition313_checked.2 r member).2.2 big
  exact ⟨choice313 r, allowed, label, exact_mask⟩

#print axioms partition313_checked
#print axioms prime313_captured

private def codes317 : Array Nat := #[
  0, 1964, 4328, 64487, 0, 0, 1972, 0, 0, 62977, 0, 0, 0, 4237, 4098, 0, 41814, 65027, 0, 0, 56094, 4149, 1956, 1967, 40539, 4121, 0, 68153, 0, 0, 4101, 0,
  46914, 0, 52014, 1968, 0, 0, 0, 48188, 53799, 0, 16669, 4335, 0, 0, 4185, 0, 0, 0, 0, 44619, 55074, 0, 0, 4137, 0, 4213, 0, 1957, 0, 43599, 68017, 0,
  0, 0, 0, 0, 0, 49974, 0, 0, 0, 0, 0, 1966, 43088, 0, 0, 0, 0, 0, 0, 4117, 1965, 61448, 0, 4189, 53034, 0, 0, 0, 0, 4141, 0, 0,
  0, 0, 1973, 4181, 61194, 0, 0, 0, 42579, 4129, 0, 0, 1974, 43854, 0, 0, 0, 0, 4336, 40794, 0, 52779, 0, 51248, 0, 0, 0, 4344, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 61897, 0, 0, 4340, 0, 0, 35694, 4157, 0, 4205, 39008, 4241, 1970, 0, 4197, 0, 53288, 0, 0, 0, 61959, 0, 0, 51759, 0, 4229, 4177,
  39774, 0, 0, 50739, 60174, 42834, 0, 36714, 4348, 0, 4209, 0, 55839, 4165, 0, 4201, 0, 4249, 0, 0, 0, 55328, 0, 47934, 1959, 0, 0, 0, 0, 0, 0, 47679,
  0, 0, 54308, 0, 0, 0, 0, 50994, 4351, 0, 0, 56348, 44874, 38499, 39519, 0, 0, 4113, 0, 0, 66997, 0, 0, 45639, 0, 60939, 1971, 4173, 0, 38754, 0, 0,
  4265, 0, 0, 0, 34419, 4350, 4217, 35948, 60428, 0, 1963, 0, 0, 0, 0, 36459, 0, 0, 0, 0, 0, 0, 45128, 0, 0, 0, 0, 0, 0, 48699, 0, 4133,
  0, 4212, 1958, 0, 4193, 52268, 69037, 0, 1969, 4342, 0, 0, 0, 0, 0, 4221, 40028, 0, 56859, 1975, 0, 4347, 0, 0, 0, 0, 4161, 0, 0, 0, 0, 0,
  50228, 0, 1962, 0, 64957, 0, 54819, 59408, 4257, 4338, 0, 0, 57114, 0, 0, 59857, 4169, 0, 37479, 0, 59154, 0, 0, 57368, 0, 0, 1960, 1961, 58134
]

def residues317 : Finset Nat := {1, 2, 3, 6, 9, 13, 14, 16, 17, 20, 21, 22, 23, 24, 25, 27, 30, 32, 34, 35, 39, 40, 42, 43, 46, 51, 52, 55, 57, 59, 61, 62, 69, 75, 76, 83, 84, 85, 87, 88, 93, 98, 99, 100, 104, 105, 108, 109, 114, 115, 117, 119, 123, 133, 136, 139, 140, 142, 143, 144, 145, 147, 149, 153, 156, 158, 159, 160, 163, 164, 165, 167, 168, 170, 172, 173, 175, 177, 181, 183, 184, 191, 194, 199, 200, 203, 204, 205, 206, 209, 212, 215, 217, 218, 219, 221, 224, 228, 229, 230, 231, 232, 234, 239, 246, 253, 255, 257, 258, 260, 261, 262, 264, 265, 271, 272, 274, 275, 277, 282, 288, 290, 292, 294, 295, 296, 297, 300, 303, 304, 306, 308, 311, 314, 315, 316}

def code317 (residue : Nat) : Nat := (codes317[residue]?).getD 0

def parts317 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code317 residue)

def choice317 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code317 residue)

theorem partition317_checked :
    (Finset.range 255) ⊆ (residues317).biUnion parts317 ∧
    (∀ residue ∈ residues317,
      parts317 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts317 residue, values index % 317 = residue) ∧
      (2 < (parts317 residue).card →
        choice317 residue ∈ Finset.range 5148 ∧
        labels (choice317 residue) = (317 : Int) ∧
        parts317 residue = masks (choice317 residue))) := by
  decide +kernel

theorem prime317_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 317 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (317 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 317 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 317 residues317 parts317
    (Finset.range 5148) masks labels partition317_checked.1
    (fun r hr => (partition317_checked.2 r hr).1)
    (fun r hr => (partition317_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition317_checked.2 r member).2.2 big
  exact ⟨choice317 r, allowed, label, exact_mask⟩

#print axioms partition317_checked
#print axioms prime317_captured

private def codes331 : Array Nat := #[
  45070, 1997, 1979, 42128, 62546, 0, 41359, 0, 0, 42497, 0, 0, 4253, 0, 4098, 0, 0, 40451, 46441, 0, 0, 4145, 42756, 0, 4205, 0, 0, 4273, 4217, 0, 4101, 0,
  0, 58176, 0, 66658, 0, 4208, 1995, 0, 0, 4230, 0, 4236, 4181, 48924, 0, 58434, 0, 0, 57919, 68456, 1989, 0, 49952, 63953, 0, 0, 44042, 43014, 0, 0, 0, 0,
  0, 0, 0, 0, 60232, 1993, 61003, 43784, 0, 1990, 45583, 0, 0, 66143, 1982, 20789, 0, 1988, 0, 53807, 0, 4153, 0, 53036, 0, 61518, 0, 4209, 69053, 0, 0, 0,
  0, 0, 4237, 0, 67013, 56378, 1978, 0, 0, 44555, 0, 0, 0, 0, 58947, 4233, 67686, 0, 4235, 0, 0, 4232, 0, 1991, 0, 0, 0, 0, 4189, 63059, 4220, 0,
  1976, 64973, 0, 0, 0, 0, 0, 0, 56891, 0, 0, 0, 4224, 64344, 0, 0, 47126, 1981, 4265, 0, 4222, 0, 4216, 0, 0, 43527, 4214, 0, 0, 64602, 0, 4129,
  0, 0, 0, 0, 68199, 1986, 0, 4121, 4227, 56120, 67428, 0, 0, 0, 0, 65372, 50210, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4257, 0, 0, 0, 0, 1999,
  0, 1987, 0, 1998, 4113, 52266, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4210, 4215, 0, 0, 4221, 0, 0, 0, 0, 0, 62288, 0, 4117, 0,
  45840, 0, 0, 0, 0, 0, 4207, 49182, 4219, 0, 0, 0, 0, 1980, 0, 0, 0, 0, 46611, 69227, 0, 0, 0, 0, 0, 4212, 0, 0, 0, 0, 0, 44812,
  0, 50980, 4105, 0, 4137, 0, 0, 0, 1996, 46098, 1994, 59975, 0, 0, 4173, 0, 0, 61260, 0, 0, 0, 52008, 53294, 0, 0, 1992, 4213, 0, 0, 4269, 0, 0,
  0, 65993, 0, 4141, 4197, 0, 0, 0, 0, 1983, 0, 0, 0, 51751, 1977, 0, 1985, 57148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49695, 1984, 0, 68714, 4109,
  0, 0, 63574, 62031, 4206, 0, 0, 0, 0, 0, 0
]

def residues331 : Finset Nat := {0, 1, 2, 3, 4, 6, 9, 12, 14, 17, 18, 21, 22, 24, 27, 28, 30, 33, 35, 37, 38, 41, 43, 44, 45, 47, 50, 51, 52, 54, 55, 58, 59, 68, 69, 70, 71, 73, 74, 77, 78, 79, 81, 83, 85, 87, 89, 91, 92, 98, 100, 101, 102, 105, 110, 111, 112, 114, 117, 119, 124, 125, 126, 128, 129, 136, 140, 141, 144, 145, 146, 148, 150, 153, 154, 157, 159, 164, 165, 167, 168, 169, 170, 175, 176, 186, 191, 193, 195, 196, 197, 210, 211, 214, 220, 222, 224, 230, 231, 232, 237, 242, 243, 249, 255, 257, 258, 260, 264, 265, 266, 267, 270, 273, 277, 278, 281, 282, 285, 289, 291, 292, 297, 301, 302, 304, 305, 315, 316, 318, 319, 322, 323, 324}

def code331 (residue : Nat) : Nat := (codes331[residue]?).getD 0

def parts331 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code331 residue)

def choice331 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code331 residue)

theorem partition331_checked :
    (Finset.range 255) ⊆ (residues331).biUnion parts331 ∧
    (∀ residue ∈ residues331,
      parts331 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts331 residue, values index % 331 = residue) ∧
      (2 < (parts331 residue).card →
        choice331 residue ∈ Finset.range 5148 ∧
        labels (choice331 residue) = (331 : Int) ∧
        parts331 residue = masks (choice331 residue))) := by
  decide +kernel

theorem prime331_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 331 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (331 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 331 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 331 residues331 parts331
    (Finset.range 5148) masks labels partition331_checked.1
    (fun r hr => (partition331_checked.2 r hr).1)
    (fun r hr => (partition331_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition331_checked.2 r member).2.2 big
  exact ⟨choice331 r, allowed, label, exact_mask⟩

#print axioms partition331_checked
#print axioms prime331_captured

private def codes337 : Array Nat := #[
  59696, 66947, 0, 4241, 4137, 4335, 4165, 0, 0, 35329, 0, 4197, 4282, 4286, 54018, 4177, 4129, 4099, 4250, 4115, 38696, 4303, 4100, 0, 0, 0, 0, 0, 0, 0, 2000, 0,
  0, 0, 0, 0, 0, 0, 4279, 4224, 59402, 0, 0, 0, 4113, 0, 0, 4229, 52285, 4262, 4233, 0, 0, 4301, 0, 4308, 4187, 41483, 0, 4102, 0, 0, 4266, 23094,
  4270, 4104, 0, 0, 0, 0, 46400, 4274, 47186, 0, 0, 0, 47413, 55658, 4240, 4135, 0, 0, 0, 4285, 4254, 4142, 4159, 4176, 0, 0, 0, 4206, 0, 0, 4338, 4243,
  38980, 0, 0, 0, 0, 4192, 43869, 0, 0, 0, 0, 4211, 4200, 0, 0, 0, 67470, 15397, 43380, 0, 47970, 0, 4302, 4190, 0, 0, 4162, 0, 0, 37483, 0, 0,
  4351, 4108, 4225, 68179, 0, 2002, 0, 0, 4122, 4124, 66466, 4174, 54831, 4183, 0, 4119, 67196, 4156, 4336, 45213, 0, 0, 4169, 4127, 4263, 4103, 4182, 4306, 0, 0, 0, 4236,
  0, 0, 0, 54307, 4219, 0, 0, 4125, 0, 0, 4188, 40281, 0, 4208, 0, 4239, 0, 0, 0, 4247, 4213, 4257, 0, 4307, 4328, 4191, 0, 4175, 0, 4152, 4158, 53519,
  0, 4116, 69112, 4146, 0, 0, 4205, 4114, 4350, 4347, 4216, 4299, 4123, 4210, 10261, 0, 4334, 4126, 4171, 57782, 4245, 4228, 4290, 4167, 4148, 0, 4201, 4134, 0, 0, 4275, 4314,
  0, 4118, 4244, 0, 4172, 0, 0, 4217, 59193, 0, 0, 0, 4273, 4214, 0, 63780, 0, 4109, 4280, 48912, 0, 4199, 4128, 4155, 42530, 4195, 4147, 0, 0, 0, 4277, 4295,
  2001, 4154, 34569, 0, 0, 0, 0, 4221, 0, 0, 4234, 0, 0, 4259, 4222, 4184, 64085, 0, 0, 0, 4298, 0, 4327, 4269, 4332, 0, 0, 0, 57516, 0, 4252, 0,
  4141, 0, 4296, 4248, 30308, 4288, 4315, 0, 4204, 4331, 4163, 4317, 4281, 4255, 4121, 38465, 0, 0, 0, 0, 4151, 0, 0, 0, 4207, 0, 4293, 4326, 4138, 0, 66632, 4180,
  4316, 58993, 0, 0, 0, 4193, 4287, 36685, 4324, 4166, 49316, 2003, 4110, 65882, 62431, 62177, 4320
]

def residues337 : Finset Nat := {0, 1, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 30, 38, 39, 40, 44, 47, 48, 49, 50, 53, 55, 56, 57, 59, 62, 63, 64, 65, 70, 71, 72, 76, 77, 78, 79, 83, 84, 85, 86, 87, 91, 94, 95, 96, 101, 102, 107, 108, 112, 113, 114, 116, 118, 119, 122, 125, 128, 129, 130, 131, 133, 136, 137, 138, 139, 140, 141, 143, 144, 145, 146, 147, 150, 151, 152, 153, 154, 155, 159, 163, 164, 167, 170, 171, 173, 175, 179, 180, 181, 183, 184, 185, 187, 189, 190, 191, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 213, 214, 215, 216, 218, 219, 222, 223, 225, 226, 228, 231, 232, 236, 237, 239, 241, 242, 243, 245, 246, 247, 248, 249, 250, 254, 255, 256, 257, 258, 263, 266, 269, 270, 271, 272, 276, 278, 279, 280, 284, 286, 288, 290, 291, 292, 293, 294, 296, 297, 298, 299, 300, 301, 302, 303, 308, 312, 314, 315, 316, 318, 319, 320, 321, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336}

def code337 (residue : Nat) : Nat := (codes337[residue]?).getD 0

def parts337 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code337 residue)

def choice337 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code337 residue)

theorem partition337_checked :
    (Finset.range 255) ⊆ (residues337).biUnion parts337 ∧
    (∀ residue ∈ residues337,
      parts337 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts337 residue, values index % 337 = residue) ∧
      (2 < (parts337 residue).card →
        choice337 residue ∈ Finset.range 5148 ∧
        labels (choice337 residue) = (337 : Int) ∧
        parts337 residue = masks (choice337 residue))) := by
  decide +kernel

theorem prime337_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 337 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (337 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 337 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 337 residues337 parts337
    (Finset.range 5148) masks labels partition337_checked.1
    (fun r hr => (partition337_checked.2 r hr).1)
    (fun r hr => (partition337_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition337_checked.2 r member).2.2 big
  exact ⟨choice337 r, allowed, label, exact_mask⟩

#print axioms partition337_checked
#print axioms prime337_captured

private def codes347 : Array Nat := #[
  4227, 4250, 44443, 44184, 0, 0, 43415, 0, 0, 2004, 46090, 4225, 0, 4113, 4098, 69476, 0, 42499, 4199, 67420, 0, 0, 44804, 69077, 0, 2009, 0, 2024, 51230, 52258, 4101, 4241,
  57140, 4189, 0, 0, 58939, 0, 4257, 0, 4181, 0, 0, 4244, 0, 0, 0, 59967, 0, 2008, 4209, 0, 0, 56112, 4211, 45832, 0, 51743, 49174, 45062, 0, 0, 0, 0,
  4206, 0, 59454, 0, 0, 4213, 0, 0, 0, 0, 0, 0, 35625, 2018, 0, 0, 67163, 4204, 0, 0, 0, 4240, 0, 0, 0, 68706, 0, 2007, 4281, 0, 0, 2020,
  0, 0, 2011, 0, 0, 0, 0, 0, 0, 4237, 4226, 0, 0, 4207, 0, 34317, 0, 50538, 4243, 4117, 64594, 4145, 68448, 47631, 50202, 0, 0, 49687, 2019, 0, 0, 0,
  66135, 2006, 0, 0, 2021, 2014, 0, 64079, 4173, 63308, 0, 0, 0, 0, 0, 4235, 0, 52000, 0, 4285, 53028, 59196, 65107, 69219, 0, 45575, 65622, 53286, 4222, 4293, 36677, 4217,
  4200, 4215, 0, 0, 0, 0, 0, 0, 0, 0, 4212, 4169, 0, 4232, 0, 0, 0, 55855, 4185, 0, 0, 2023, 2012, 0, 58168, 0, 0, 0, 61252, 0, 0, 0,
  62280, 0, 0, 0, 68057, 0, 4201, 0, 64336, 0, 0, 4177, 0, 0, 2017, 2022, 0, 57398, 0, 0, 0, 0, 0, 4273, 0, 0, 0, 66650, 2013, 0, 48146, 0,
  0, 0, 4305, 0, 0, 0, 47888, 0, 66392, 0, 0, 0, 56883, 0, 0, 4228, 0, 0, 0, 4198, 0, 0, 57911, 0, 0, 0, 0, 0, 4161, 0, 0, 0,
  0, 0, 4105, 0, 0, 0, 0, 68191, 0, 2010, 46860, 0, 0, 0, 0, 0, 4297, 0, 0, 0, 0, 0, 0, 4269, 0, 0, 0, 0, 4129, 0, 0, 0,
  0, 0, 0, 52771, 0, 0, 0, 0, 0, 4242, 66017, 0, 0, 0, 0, 4239, 2016, 0, 0, 0, 4220, 0, 0, 0, 0, 49944, 0, 53799, 0, 0, 0, 0,
  4224, 0, 0, 0, 2005, 0, 67678, 2015, 4133, 0, 4121, 0, 65364, 0, 0, 0, 4234, 4210, 4141, 0, 0, 4153, 0, 0, 0, 0, 0
]

def residues347 : Finset Nat := {0, 1, 2, 3, 6, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 36, 38, 40, 43, 47, 49, 50, 53, 54, 55, 57, 58, 59, 64, 66, 69, 76, 77, 80, 81, 85, 89, 91, 92, 95, 98, 105, 106, 109, 111, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 128, 129, 132, 133, 135, 136, 137, 143, 145, 147, 148, 149, 150, 151, 153, 154, 155, 156, 157, 158, 159, 160, 161, 170, 171, 173, 177, 178, 181, 182, 184, 188, 192, 196, 198, 200, 203, 206, 207, 209, 215, 219, 220, 222, 226, 230, 232, 236, 239, 243, 246, 252, 258, 263, 265, 266, 272, 279, 284, 291, 297, 298, 303, 304, 308, 313, 315, 320, 324, 326, 327, 328, 330, 332, 336, 337, 338, 341}

def code347 (residue : Nat) : Nat := (codes347[residue]?).getD 0

def parts347 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code347 residue)

def choice347 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code347 residue)

theorem partition347_checked :
    (Finset.range 255) ⊆ (residues347).biUnion parts347 ∧
    (∀ residue ∈ residues347,
      parts347 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts347 residue, values index % 347 = residue) ∧
      (2 < (parts347 residue).card →
        choice347 residue ∈ Finset.range 5148 ∧
        labels (choice347 residue) = (347 : Int) ∧
        parts347 residue = masks (choice347 residue))) := by
  decide +kernel

theorem prime347_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 347 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (347 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 347 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 347 residues347 parts347
    (Finset.range 5148) masks labels partition347_checked.1
    (fun r hr => (partition347_checked.2 r hr).1)
    (fun r hr => (partition347_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition347_checked.2 r member).2.2 big
  exact ⟨choice347 r, allowed, label, exact_mask⟩

#print axioms partition347_checked
#print axioms prime347_captured

private def codes349 : Array Nat := #[
  0, 4327, 2045, 64230, 66058, 0, 4324, 0, 22323, 64257, 0, 4314, 0, 42634, 2025, 0, 2047, 2026, 4288, 0, 4287, 67086, 64516, 40285, 4160, 4303, 0, 4239, 0, 0, 36613, 0,
  4290, 4270, 4274, 0, 4242, 0, 0, 0, 2042, 22559, 0, 62131, 4286, 0, 0, 0, 0, 0, 0, 0, 0, 2028, 4282, 0, 0, 4136, 0, 2027, 0, 4272, 0, 0,
  0, 4256, 4195, 0, 4190, 0, 0, 34164, 4210, 0, 0, 0, 0, 4263, 34619, 0, 4291, 4318, 4130, 0, 4219, 2030, 32536, 4172, 0, 0, 37411, 0, 0, 4276, 4264, 0,
  0, 0, 0, 0, 0, 0, 60218, 0, 0, 0, 4251, 0, 0, 0, 4284, 0, 4159, 4170, 4320, 4227, 0, 4248, 0, 0, 0, 4134, 2039, 0, 0, 4310, 4252, 43345,
  2040, 0, 4156, 0, 0, 0, 17964, 4311, 0, 57936, 4240, 4262, 0, 0, 0, 0, 0, 0, 0, 4271, 0, 4175, 4202, 0, 0, 65287, 0, 4236, 0, 4224, 4128, 4247,
  0, 0, 0, 4148, 0, 0, 0, 0, 4267, 4192, 0, 57447, 0, 4235, 0, 4135, 0, 0, 0, 4259, 0, 0, 0, 2038, 2031, 0, 4132, 0, 4182, 0, 4250, 4294,
  0, 39265, 4194, 0, 54565, 4258, 0, 0, 0, 4163, 0, 4266, 0, 0, 4292, 4124, 55346, 0, 0, 0, 53545, 0, 0, 0, 4299, 4232, 68371, 0, 0, 0, 0, 0,
  4200, 4280, 66572, 4244, 4203, 41305, 4152, 0, 0, 2032, 0, 0, 0, 4151, 58550, 0, 4188, 0, 2036, 0, 0, 0, 0, 51505, 4143, 0, 0, 0, 42325, 4228, 0, 4302,
  0, 4298, 2029, 0, 4178, 0, 2034, 0, 0, 0, 0, 0, 0, 4144, 4279, 0, 0, 0, 4254, 0, 4139, 4180, 0, 0, 0, 2044, 4312, 4214, 4222, 4183, 2033, 4231,
  4283, 0, 0, 4198, 0, 2035, 2043, 0, 4179, 61318, 56605, 4268, 4171, 0, 2046, 57625, 0, 4187, 0, 21019, 0, 0, 66315, 4191, 4174, 0, 4158, 0, 2037, 0, 0, 0,
  2041, 4243, 0, 4206, 4186, 0, 0, 36205, 0, 0, 0, 0, 0, 0, 4166, 0, 0, 0, 4260, 0, 0, 0, 0, 4138, 0, 4255, 0, 0, 0
]

def residues349 : Finset Nat := {1, 2, 3, 4, 6, 8, 9, 11, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 30, 32, 33, 34, 36, 40, 41, 43, 44, 53, 54, 57, 59, 61, 65, 66, 68, 71, 72, 77, 78, 80, 81, 82, 84, 85, 86, 87, 90, 93, 94, 102, 106, 110, 112, 113, 114, 115, 117, 121, 122, 125, 126, 127, 128, 130, 134, 135, 137, 138, 139, 147, 149, 150, 153, 155, 157, 158, 159, 163, 168, 169, 171, 173, 175, 179, 183, 184, 186, 188, 190, 191, 193, 194, 196, 197, 201, 203, 206, 207, 208, 212, 216, 217, 218, 224, 225, 226, 227, 228, 229, 230, 233, 237, 238, 240, 242, 247, 248, 252, 253, 255, 257, 258, 260, 262, 269, 270, 274, 276, 277, 281, 282, 283, 284, 285, 286, 287, 288, 291, 293, 294, 296, 297, 298, 299, 300, 302, 303, 305, 307, 310, 311, 312, 314, 316, 320, 321, 323, 324, 327, 334, 338, 343, 345}

def code349 (residue : Nat) : Nat := (codes349[residue]?).getD 0

def parts349 (residue : Nat) : Finset Nat :=
  TenFactorSmallPrimeEncoding.part (code349 residue)

def choice349 (residue : Nat) : Nat :=
  TenFactorSmallPrimeEncoding.choice (code349 residue)

theorem partition349_checked :
    (Finset.range 255) ⊆ (residues349).biUnion parts349 ∧
    (∀ residue ∈ residues349,
      parts349 residue ⊆ Finset.range 255 ∧
      (∀ index ∈ parts349 residue, values index % 349 = residue) ∧
      (2 < (parts349 residue).card →
        choice349 residue ∈ Finset.range 5148 ∧
        labels (choice349 residue) = (349 : Int) ∧
        parts349 residue = masks (choice349 residue))) := by
  decide +kernel

theorem prime349_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 349 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (349 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 349 = residue) =
        masks choice := by
  apply FiniteResiduePartitions.residue_class_captured
    (Finset.range 255) values 349 residues349 parts349
    (Finset.range 5148) masks labels partition349_checked.1
    (fun r hr => (partition349_checked.2 r hr).1)
    (fun r hr => (partition349_checked.2 r hr).2.1) ?_ residue large
  intro r member big
  obtain ⟨allowed, label, exact_mask⟩ :=
    (partition349_checked.2 r member).2.2 big
  exact ⟨choice349 r, allowed, label, exact_mask⟩

#print axioms partition349_checked
#print axioms prime349_captured

def primes : Finset Nat := {251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349}

theorem captured (prime : Nat) (member : prime ∈ primes) (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % prime = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (prime : Int) ∧
      (Finset.range 255).filter (fun index => values index % prime = residue) =
        masks choice := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with h251 | h257 | h263 | h269 | h271 | h277 | h281 | h283 | h293 | h307 | h311 | h313 | h317 | h331 | h337 | h347 | h349
  · subst prime
    exact prime251_captured residue large
  · subst prime
    exact prime257_captured residue large
  · subst prime
    exact prime263_captured residue large
  · subst prime
    exact prime269_captured residue large
  · subst prime
    exact prime271_captured residue large
  · subst prime
    exact prime277_captured residue large
  · subst prime
    exact prime281_captured residue large
  · subst prime
    exact prime283_captured residue large
  · subst prime
    exact prime293_captured residue large
  · subst prime
    exact prime307_captured residue large
  · subst prime
    exact prime311_captured residue large
  · subst prime
    exact prime313_captured residue large
  · subst prime
    exact prime317_captured residue large
  · subst prime
    exact prime331_captured residue large
  · subst prime
    exact prime337_captured residue large
  · subst prime
    exact prime347_captured residue large
  · subst prime
    exact prime349_captured residue large

#print axioms captured
end A154258.TenFactorSmallPrimeCapture003
