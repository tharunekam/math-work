import Sparse4060Base

open BooleanRowDual AdditiveCombinatorics
open Erdos66Certificates.SparseSubcube Erdos66Certificates.SparseDual
open Erdos66Certificates.FrozenRows

namespace Erdos66Certificates.Sparse4060

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def n1L : List (Row × ℕ) := [(4, 57), (7, 43), (8, 256), (10, 2), (12, 92), (15, 86), (17, 26), (21, 31), (24, 1), (27, 7), (28, 30), (32, 19), (34, 4), (35, 12), (39, 4), (42, 2), (45, 4), (46, 1), (47, 11), (48, 11), (52, 16)]
private def n1U : List (Row × ℕ) := [(0, 256), (1, 256), (2, 15), (3, 83), (5, 100), (6, 231), (9, 124), (11, 170), (13, 196), (14, 11), (16, 44), (18, 49), (19, 25), (22, 17), (23, 16), (26, 2), (29, 32), (30, 3), (33, 55), (36, 5), (37, 4), (38, 11), (40, 2), (44, 30), (49, 7), (50, 1), (51, 5), (53, 256)]
private def n1V : ℕ := 0x20010007804001e20f00785bc3de16f037853c0de06f03781bc0de06f03781bc39e06f197873c65e34f1978d3c79e34f0078f4001e04ef07813c1de06f02783bc09e010008003fc1de8ff57ffbfe9fccff17f5bfadfdaff17f6bfb5fd2fed8003f89faefe07ebbf85facfd6769bf820010007fbbb6dff4fff8004001ffafc97febf25f8efce7e4bb8dd8affe7fbbf6dfc4fe37743f89df2fcc7f7bfa1fbcfc1774bf26000ffb7f83fc9fd8ee678c3fe5ff0f017d8bf71f8eed27efbfc1fff0007ffbeb5ffcfff7ff4001df8ff5818bf31fb0ef27f73be5fa8fea7ec4001fff0007ff3b11ffcecf7694005feafeb7d73ff2000fb18003a65fbcfd07ea3ba1f8f0007c43df9fc4fa07d73f05f98f8c7be3eb1f84ef87e6bd29ff8fdb8003be5fcefff7ffbfd5fd2fc2770bffdfcafd37b63ffdfe8e5e7e83e35f8cf977ffbad1f4afca7ac3ea5f8cfcc7ffbf4df10f0f7dd3ffdcbef747d33fcdf38f637cfbefde72e61754bb31e10ef96b73ba9ebef5d8003f6de3d0008003f86000f567063fbde88ea576d35e5e24ed5769bb2df0aea674c3bfddf8d9e7144005e70dc87ddba0dee2f827d3bfdded9001800bfb9ca0f237eb37f9a68f34789bb71ef500078839c9b22f9f7f13a66000e7077b3d55e74fbd7843b76056ee07864002002fe87d5c005e32ceb7663fd1f58f3c80035edea10017d5c001b60da374337f5e3ce107f83135a10e4c

theorem n1 : Reject pred 0x800000000000000000000000000000000000000000000000 0 :=
  rejects coeff small lo hi rowWord n1L n1U width guard guardWord n1V
    (fixedBits 0x800000000000000000000000000000000000000000000000 0) (by decide) (by decide) rowWord_eq guardWord_eq
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def n2L : List (Row × ℕ) := [(4, 61), (7, 34), (8, 256), (10, 11), (12, 95), (15, 92), (17, 29), (21, 40), (24, 6), (32, 33), (34, 6), (35, 3), (41, 17), (42, 13), (45, 9), (46, 2), (47, 10), (48, 13), (52, 23)]
private def n2U : List (Row × ℕ) := [(0, 256), (1, 256), (2, 22), (3, 80), (5, 128), (6, 189), (9, 135), (11, 169), (13, 191), (16, 63), (18, 45), (19, 27), (20, 4), (22, 22), (23, 24), (25, 9), (31, 10), (33, 75), (38, 7), (40, 34), (43, 11), (44, 33), (49, 2), (50, 2), (51, 6), (53, 256)]
private def n2V : ℕ := 0x20010007804001e2ef00788bc55e22f0d787bc35e1af0d786bc35e1af0d786bc69e1af2478d3c91e4cf247933cbde4cf0e7924039e20eec7883c59e24f217783c85dfefff7ffbfa1dd0fee8003fc1fb0fe97f0bfa5fd6fe97f5bfadfc4feb7ffbfa5fa8fd47ea3f71fa4fd275d3fba0030017f93b21fc10007ff3fb1fbcfb78003f21f2afb77dbbb95d5b0007f63f3dfaafd376ebf71dd8fb67edbf4dfc4fd175a3f21ff30007dbbf5dfaaed57983f2dfe4ee67ccbef1f3aed27eb3fa60010008003dfdfb8ffc7fabfedddf0007e93fc5f72ee37f2bbc9f70fed7d14001fc0fec8003b95fc6e95757c001ffcfc87cdc002000f8c800ba55fcefd37f0bb99fc50017ba3dcdf92fbd7c03ea5fcef527c9bd2df74ef77d63d55ffcfd08003badfff0008004001f4efba7754005fb30017c04001fa4e567fcbdf5fa2fb97f93aa5f64fbc7b3becdffefda803bf4df6af047d83ff5d1ef637e1bf3df76f667d53f55e58e5774b3c35df8f0b6c43b95f12f388003ee1dfefff8003ed6000f4671d3f3df2aeab771b5f5e50ec776e3b6deb0eab754bb0ddfad96720c001ec0dd57e83a11ef6f7a7c9c001ee30008003f65cb8f0980037bdab4f4378b3b2df36fff776b915baefb87ebba41ffce5f7883d85eeef847823b3604eefd7943f79fff0007ddbfb9e02cde77bbfc5f98f0d7ffb6e5deb0007da3ffdafad867403829de8df97e7b1cda5ae57

theorem n2 : Reject pred 0 0x800000000000000000000000000000000000000000000000 :=
  rejects coeff small lo hi rowWord n2L n2U width guard guardWord n2V
    (fixedBits 0 0x800000000000000000000000000000000000000000000000) (by decide) (by decide) rowWord_eq guardWord_eq
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem n0 : Reject pred 0 0 :=
  reject_split 0 0 0x800000000000000000000000000000000000000000000000 0x800000000000000000000000000000000000000000000000 (⟨191,by decide⟩ : Col)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n1 n2

end Erdos66Certificates.Sparse4060

#print axioms Erdos66Certificates.Sparse4060.n0
