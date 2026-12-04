/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart14

theorem W19SchipperusTwoPositive.ordinalCardinalRamsey_double_omega_square.{u} :
    OrdinalCardinalRamsey ((Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 ^ (2 : ℕ)))
      (Ordinal.omega0 ^ (Ordinal.omega0 ^ (2 : ℕ))) 3 :=
  Erdos591Proof.HeightTwoGame.ramseyOfPositiveOpening Erdos591Proof.HeightTwoGame.triangle
