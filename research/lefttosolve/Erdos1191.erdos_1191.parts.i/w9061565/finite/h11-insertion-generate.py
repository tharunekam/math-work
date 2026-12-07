"""Regenerate the Lean packed deletion certificate from the archived CSV."""
from collections import defaultdict
import csv
from hashlib import sha256
from pathlib import Path

folder = Path(__file__).resolve().parent
raw = (folder / "h11-insertion-packing.csv").read_bytes()
if sha256(raw).hexdigest() != "0fc018a97a2d92d3f914ae3154eba5ff79d7d31ad42c88d463567d28c276b5ff":
    raise ValueError("wrong packing CSV")
packs = defaultdict(list)
for fields in list(csv.reader(raw.decode().splitlines()))[1:]:
    x,k,i,j = map(int,fields)
    if not (0 <= k <= 2049 and 0 <= i <= j < 2049):
        raise ValueError("index")
    packs[x].append((k*2050+i)*2050+j)
if len(packs) != 290 or any(len(v)!=50 for v in packs.values()):
    raise ValueError("unexpected coverage")

out = ["import H11InsertionPacking","", "namespace H11InsertionLower", "",
       "open H11InsertionPacking (Old checked)", "open H11Obstruction (mark)", "",
       "set_option maxRecDepth 32000", "set_option maxHeartbeats 8000000", "",
       "/-- Entries encode (other,left,right) in base 2050. -/", "private def table : ℕ → List ℕ"]
for x, vals in sorted(packs.items()):
    out.append(f"  | {x} => [" + ",".join(map(str,vals)) + "]")
out.append("  | _ => []")
out.append("""
private def oldLow (x : ℕ) : Prop := ∃ k : Fin 8, mark k.val = x
private instance (x : ℕ) : Decidable (oldLow x) := by unfold oldLow; infer_instance

private def gate (x : ℕ) : Bool :=
  if x < 298 then if oldLow x then true else checked x (table x) else true

private def block (b : ℕ) : Bool :=
  (List.range 10).all (fun k => gate (10*b+k))
""")
for b in range(30):
    out.append(f"private theorem ok{b} : block {b} = true := by decide")
out.append("""
private theorem block_ok (b : ℕ) (hb : b < 30) : block b = true := by
  interval_cases b""")
for b in range(30): out.append(f"  · exact ok{b}")
out.append("""
theorem lower_bound (x : ℕ) (hsmall : x < 298) (hx : x ∉ Old) (D : Finset ℕ)
    (restored : IsSidon (insert x (Old \\ (D : Set ℕ)))) : 50 ≤ D.card := by
  have hb : x/10 < 30 := by omega
  have hall := block_ok (x/10) hb
  have hmem : x%10 ∈ List.range 10 := List.mem_range.mpr (by omega)
  have hgate := List.all_eq_true.mp hall (x%10) hmem
  have he : 10*(x/10) + x%10 = x := by omega
  change gate (10*(x/10)+x%10) = true at hgate
  rw [he] at hgate
  have hnot : ¬ oldLow x := by
    rintro ⟨k, h⟩
    exact hx ⟨k.val, by omega, h⟩
  have hchecked : checked x (table x) = true := by simpa [gate,hsmall,hnot] using hgate
  exact H11InsertionPacking.packing_sound hx (table x) hchecked D restored

end H11InsertionLower
""")
(folder / "H11InsertionLower.lean").write_text("\n".join(out))
(folder / "h11-insertion-probe.lean").write_text("import H11InsertionPacking\nset_option maxRecDepth 32000\nset_option maxHeartbeats 8000000\nexample : H11InsertionPacking.checked 2 [" + ",".join(map(str,packs[2])) + "] = true := by decide\n")
