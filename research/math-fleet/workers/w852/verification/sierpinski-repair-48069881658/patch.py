from pathlib import Path
import os
p = Path("checker") / os.environ["TARGET"]
s = p.read_text(encoding="utf-8")
changes = [
("""    have hclass : p % 278460 = 1 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (16380 : ℕ).Coprime 17)).mp ⟨hbase, h17⟩""",
"""    have hb : p ≡ 1 [MOD 16380] := by
      change p % 16380 = 1
      exact hbase
    have hs : p ≡ 1 [MOD 17] := by
      change p % 17 = 1
      exact h17
    have hc : p ≡ 1 [MOD 278460] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (16380 : ℕ).Coprime 17)).mp ⟨hb, hs⟩
    have hclass : p % 278460 = 1 := by
      change p % 278460 = 1 at hc
      exact hc"""),
("""    · obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 278460 * k + 1 := ⟨p / 278460, by omega⟩
      subst p
      obtain ⟨x, hx, _, u, v, huv, hu, hv⟩ :=
        rest k hp hlarge hcomp hf4 hd9 hshift h5 h4 h9 h9' h14 h14' hits""",
"""    · have hk : p = 278460 * (p / 278460) + 1 := by
        simpa only [hclass, Nat.add_comm 1] using (Nat.mod_add_div p 278460).symm
      have hrest := rest (p / 278460)
      dsimp only at hrest
      rw [← hk] at hrest
      obtain ⟨x, hx, _, u, v, huv, hu, hv⟩ :=
        hrest hp hlarge hcomp hf4 hd9 hshift h5 h4 h9 h9' h14 h14' hits"""),
("\ntheorem main : H1 → H2 →","\nset_option maxHeartbeats 1000000 in\ntheorem main : H1 → H2 →")
]
for old, new in changes:
    assert s.count(old) == 1, old
    s = s.replace(old, new)
p.write_text(s, encoding="utf-8")
