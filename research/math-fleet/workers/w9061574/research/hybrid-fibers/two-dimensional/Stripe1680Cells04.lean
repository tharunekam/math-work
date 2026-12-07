import Stripe1680Data

namespace Erdos203Work.Stripe1680

open PeriodicDiagonal StripeCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def words70 : Fin 27 → ℕ :=
  ![0x11343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d13,
    0x10f47d6943d1f59d0f47d2343d1f5a50f47d6743d1f48d0f47d6943d1f59d0f47d23,
    0x16c47d0f5951f43d6f47d0f5b11f43d6547d0f5b51f43d6c47d0f5951f43d6b47d0f,
    0x11343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d13,
    0x10f47d6843d1f5a10f47d2343d1f5a10f47d6843d1f48d0f47d6843d1f5a10f47d23,
    0x16547d0f5b91f43d6747d0f5951f43d6d47d0f59d1f43d6547d0f5b91f43d6747d0f,
    0x11343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d13,
    0x10f47d6743d1f5a50f47d2343d1f59d0f47d6943d1f48d0f47d6743d1f5a50f47d23,
    0x16747d0f5ad1f43d6547d0f59d1f43d6c47d0f5951f43d6747d0f5b11f43d6547d0f,
    0x11343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d13,
    0x10f47d6943d1f59d0f47d2343d1f5a50f47d6743d1f48d0f47d6943d1f59d0f47d23,
    0x16c47d0f5951f43d6b47d0f5b11f43d6547d0f5c11f43d6c47d0f5951f43d6f47d0f,
    0x11343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d13,
    0x10f47d6a43d1f5990f47d2343d1f5a90f47d6643d1f48d0f47d6a43d1f5990f47d23,
    0x16547d0f5b51f43d6747d0f5951f43d6e47d0f59d1f43d6547d0f5b91f43d6747d0f,
    0x11343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d13,
    0x10f47d6743d1f5a50f47d2343d1f59d0f47d6943d1f48d0f47d6743d1f5a50f47d23,
    0x16747d0f5b11f43d6547d0f59d1f43d6b47d0f5951f43d6747d0f5b11f43d6547d0f,
    0x11343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d13,
    0x10f47d6943d1f59d0f47d2343d1f5a50f47d6743d1f48d0f47d6943d1f59d0f47d23,
    0x16c47d0f5951f43d7147d0f5b11f43d6547d0f5ad1f43d6c47d0f5951f43d6d47d0f,
    0x11343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d13,
    0x10f47d6643d1f5a90f47d2343d1f5990f47d6a43d1f48d0f47d6643d1f5a90f47d23,
    0x16547d0f5b91f43d6747d0f5951f43d6e47d0f59d1f43d6547d0f5b51f43d6747d0f,
    0x11343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d1344d0f44d1343d13,
    0x10f47d6743d1f5a50f47d2343d1f59d0f47d6943d1f48d0f47d6743d1f5a50f47d23,
    0x16747d0f5b11f43d6547d0f59d1f43d6c47d0f5951f43d6747d0f5ad1f43d6547d0f]

private def factor70 (u v : ℕ) : ℕ :=
  digit (words70 ⟨u % 27, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts70 (u v : ℕ) : Prop :=
  RowCheck (row (factor70 u v)) (42943 + 105840 * u) (78960 + 105840 * v) 2857680

private theorem check70Rows0 : ∀ (j : Fin 24) (v : Fin 27),
    accepts70 (0 + j.val) v.val := by decide

private theorem check70Rows24 : ∀ (j : Fin 3) (v : Fin 27),
    accepts70 (24 + j.val) v.val := by decide

private theorem check70 (u v : Fin 27) : accepts70 u.val v.val := by
  by_cases bound0 : u.val < 24
  · let j : Fin 24 := ⟨u.val - 0, by omega⟩
    have heq : 0 + j.val = u.val := by dsimp [j]; omega
    simpa only [heq] using check70Rows0 j v
  let j : Fin 3 := ⟨u.val - 24, by omega⟩
  have heq : 24 + j.val = u.val := by dsimp [j]; omega
  simpa only [heq] using check70Rows24 j v

theorem cell70 : Cell A m 42943 78960 105840 := by
  apply split_cell (A := A) (m := m) (k := 42943) (l := 78960) (H := 105840) (n := 27) (by decide)
  intro u v
  exact row_cell (row_valid _) (check70 u v)

private def words71 : Fin 3 → ℕ :=
  ![0x11c4411f,
    0x1104551f,
    0x11c45510]

private def factor71 (u v : ℕ) : ℕ :=
  digit (words71 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts71 (u v : ℕ) : Prop :=
  RowCheck (row (factor71 u v)) (58063 + 105840 * u) (94080 + 105840 * v) 317520

private theorem check71 : ∀ (u v : Fin 3), accepts71 u.val v.val := by decide

theorem cell71 : Cell A m 58063 94080 105840 := by
  apply split_cell (A := A) (m := m) (k := 58063) (l := 94080) (H := 105840) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check71 u v)

private def words72 : Fin 3 → ℕ :=
  ![0x11f47115,
    0x11f47115,
    0x11f47115]

private def factor72 (u v : ℕ) : ℕ :=
  digit (words72 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts72 (u v : ℕ) : Prop :=
  RowCheck (row (factor72 u v)) (73183 + 105840 * u) (18480 + 105840 * v) 317520

private theorem check72 : ∀ (u v : Fin 3), accepts72 u.val v.val := by decide

theorem cell72 : Cell A m 73183 18480 105840 := by
  apply split_cell (A := A) (m := m) (k := 73183) (l := 18480) (H := 105840) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check72 u v)

private def words73 : Fin 28 → ℕ :=
  ![0x5d1745d1745d1745d1745d1745d1745d1745d1745d1745d1745d1745d1745d1745d174,
    0x5fd775ed7a605725d57f5dd7b5e9815c9755fd775ed7a605725d57f5dd7b5e9815c975,
    0x601805d9775d579601806017a5dd7560180601805d9775d579601806017a5dd7560180,
    0x6057a5d57e5fd775f1815e9755f97f5d97c6057a5d57e5fd775f1815e9755f97f5d97c,
    0x5cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd73,
    0x5f17f5dd795d9755c97c5fd776057d5d5725f17f5dd795d9755c97c5fd776057d5d572,
    0x5d9815ed755dd7a5f9796057b5d5775e97e5d9815ed755dd7a5f9796057b5d5775e97e,
    0x5e1755e1785e1785dd785d5785d9785e1775e1755e1785e1785dd785d5785d9785e177,
    0x5fd775ed7a6057c5d57f5dd7b5e9815f1755fd775ed7a6057c5d57f5dd7b5e9815f175,
    0x5c9805d9775d579601726017a5dd75601805c9805d9775d579601726017a5dd7560180,
    0x6057a5d57e5fd775f1815e9755f97f5d97c6057a5d57e5fd775f1815e9755f97f5d97c,
    0x5cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd73,
    0x5f17f5dd795d9755e97c5fd776057d5d57a5f17f5dd795d9755e97c5fd776057d5d57a,
    0x5d9725ed755dd7a5f9795c97b5d5775e97e5d9725ed755dd7a5f9795c97b5d5775e97e,
    0x5d1745d1745d1745d1745d1745d1745d1745d1745d1745d1745d1745d1745d1745d174,
    0x5fd775ed7a6057c5d57f5dd7b5e9815f1755fd775ed7a6057c5d57f5dd7b5e9815f175,
    0x601805d9775d579601806017a5dd7560180601805d9775d579601806017a5dd7560180,
    0x6057a5c97e5fd775f1815e9725f97f5d97c6057a5c97e5fd775f1815e9725f97f5d97c,
    0x5cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd735cd73,
    0x5f17f5dd795d9755e97c5fd776057d5d57a5f17f5dd795d9755e97c5fd776057d5d57a,
    0x5d9815ed755dd7a5f9796057b5d5775e97e5d9815ed755dd7a5f9796057b5d5775e97e,
    0x5f5755ed725e97f5dd7d5d57b5c9795fd775f5755ed725e97f5dd7d5d57b5c9795fd77,
    0x5fd775ed7a6057c5d57f5dd7b5e9815f1755fd775ed7a6057c5d57f5dd7b5e9815f175,
    0x601805d9775d579601806017a5dd7560180601805d9775d579601806017a5dd7560180,
    0x6057a5d57e5fd775f1815e9755f97f5d97c6057a5d57e5fd775f1815e9755f97f5d97c,
    0x5cd735cd735c9735cd735cd735cd725cd735cd735cd735c9735cd735cd735cd725cd73,
    0x5f17f5dd795d9755e97c5fd776057d5d57a5f17f5dd795d9755e97c5fd776057d5d57a,
    0x5d9815ed755dd7a5f9796057b5d5775e97e5d9815ed755dd7a5f9796057b5d5775e97e]

private def factor73 (u v : ℕ) : ℕ :=
  digit (words73 ⟨u % 28, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts73 (u v : ℕ) : Prop :=
  RowCheck (row (factor73 u v)) (73183 + 105840 * u) (78960 + 105840 * v) 2963520

private theorem check73Rows0 : ∀ (j : Fin 23) (v : Fin 28),
    accepts73 (0 + j.val) v.val := by decide

private theorem check73Rows23 : ∀ (j : Fin 5) (v : Fin 28),
    accepts73 (23 + j.val) v.val := by decide

private theorem check73 (u v : Fin 28) : accepts73 u.val v.val := by
  by_cases bound0 : u.val < 23
  · let j : Fin 23 := ⟨u.val - 0, by omega⟩
    have heq : 0 + j.val = u.val := by dsimp [j]; omega
    simpa only [heq] using check73Rows0 j v
  let j : Fin 5 := ⟨u.val - 23, by omega⟩
  have heq : 23 + j.val = u.val := by dsimp [j]; omega
  simpa only [heq] using check73Rows23 j v

theorem cell73 : Cell A m 73183 78960 105840 := by
  apply split_cell (A := A) (m := m) (k := 73183) (l := 78960) (H := 105840) (n := 28) (by decide)
  intro u v
  exact row_cell (row_valid _) (check73 u v)

private def words74 : Fin 3 → ℕ :=
  ![0x11c4551f,
    0x11c4551f,
    0x11c4551f]

private def factor74 (u v : ℕ) : ℕ :=
  digit (words74 ⟨u % 3, Nat.mod_lt _ (by decide)⟩) v

private abbrev accepts74 (u v : ℕ) : Prop :=
  RowCheck (row (factor74 u v)) (88303 + 105840 * u) (48720 + 105840 * v) 317520

private theorem check74 : ∀ (u v : Fin 3), accepts74 u.val v.val := by decide

theorem cell74 : Cell A m 88303 48720 105840 := by
  apply split_cell (A := A) (m := m) (k := 88303) (l := 48720) (H := 105840) (n := 3) (by decide)
  intro u v
  exact row_cell (row_valid _) (check74 u v)

end Erdos203Work.Stripe1680
