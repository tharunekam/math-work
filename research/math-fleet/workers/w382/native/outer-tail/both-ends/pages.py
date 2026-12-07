"""Decode the checked binary forest into twelve ordinary Lean translation units."""
import base64
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
TAILS = [6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,7744743,7744749,7744967,7769799]
NS = "FourTermInterval.OuterTwenty.Contiguous"


def make_pages(build):
    raw = base64.b64decode((HERE / "certificate.b64").read_text().strip(), validate=True)
    winners = json.loads((HERE / "equality.json").read_bytes())
    assert len(raw) == 115064 and len(winners) == len(set(winners)) == 54
    cursor = 0
    nodes = 0

    def read():
        nonlocal cursor
        value = raw[cursor]
        cursor += 1
        return value

    def expression():
        nonlocal nodes
        nodes += 1
        tag = read()
        if tag < 90:
            return f"(.split {tag} {expression()} {expression()})"
        if tag == 90:
            return f"(.enclosed {winners[read()]})"
        assert tag >= 100, tag
        pairs = ",".join(f"({read()},{read()})" for _ in range(tag-100))
        return f"(.packed [{pairs}])"

    modules = []
    for i, left in enumerate(TAILS):
        module = f"OuterEndPage{i:02}"
        statements = ["import OuterEndWords", "", f"namespace {NS}",
                      "set_option maxHeartbeats 0", "set_option maxRecDepth 131072", ""]
        for j, right in enumerate(TAILS):
            name = f"p{i:02}_{j:02}"
            seed = left | (right << 67)
            statements.extend([
                f"private def {name}Tree : Tree := {expression()}", "",
                f"private theorem {name} {{s : Nat → Bool}} (free : Free s 90)",
                f"    (hl : leftEnd s = {left}) (hr : rightEnd s = {right}) : Result s winners := by",
                f"  have held := held_pair (seed := {seed}) hl hr (by decide) (by decide +kernel)",
                f"  exact sound {name}Tree winners {seed} 0 (by decide +kernel) free held (by simp)", ""])
        statements.extend([f"theorem left{i} {{s : Nat → Bool}} (free : Free s 90) (hl : leftEnd s = {left})",
                          "    (membership : rightEnd s ∈ fourteen) : Result s winners := by",
                          "  simp only [fourteen, List.mem_cons, List.not_mem_nil, or_false] at membership",
                          "  rcases membership with " + " | ".join(["h"]*len(TAILS))])
        statements.extend(f"  · exact p{i:02}_{j:02} free hl h" for j in range(len(TAILS)))
        statements.extend(["", f"end {NS}", ""])
        (build / (module + ".lean")).write_text("\n".join(statements), encoding="utf-8", newline="\n")
        modules.append(module)
    assert cursor == len(raw) and nodes == 31824
    return modules
