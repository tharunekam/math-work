/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted finite-cardinal Erdős 590 proof in lefttosolve2/open-math-agents,
commit cee0a6c644be72d5a27c43f1c6a17e1dde067a92, Git blob f0e4f908e2321e6538488fcb6c9379f26f25f0ee.
Original proof: open-math-agents contributors; mathematical argument of Milner and Larson.
The proof bodies are unchanged. Imports and the exported theorem are adapted to the w19 helper collection.
-/
import W19ChangPart6

theorem W19ChangPositive.ordinalCardinalRamsey_omega_opow_omega.{u} (m : ℕ) :
    OrdinalCardinalRamsey ((Ordinal.omega0 : Ordinal.{u}) ^ Ordinal.omega0)
      (Ordinal.omega0 ^ Ordinal.omega0) m :=
  Erdos590Finite.milner_larson_ordinal m
