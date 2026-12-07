"""Generate ordinary Lean source from the exact, independently checked terminal certificate."""
from pathlib import Path
import base64
import json

HERE = Path(__file__).resolve().parent
NS = "Erdos142Interval90.TerminalFar"


def generate(build):
    rows = [[int(x) for x in line.split()] for line in (HERE / "contexts.tsv").read_text().splitlines()]
    binary = base64.b64decode((HERE / "certificate.b64").read_text().strip(), validate=True)
    parts = json.loads((HERE / "partitions.json").read_bytes())
    assert len(rows) == 2565 and len(binary) == 15012 and len(parts) == 501
    assert all(sum(p) == 23 and all(1 <= n <= 20 for n in p) for p in parts)
    index = nodes = 0

    def read():
        nonlocal index
        byte = binary[index]
        index += 1
        return byte

    def tree():
        nonlocal nodes
        nodes += 1
        tag = read()
        if tag < 128:
            assert 67 <= tag < 90
            return f"(.split {tag} {tree()} {tree()})"
        cuts = parts[((tag & 127) << 8) | read()]
        return "(.leaf [" + ",".join(map(str,cuts)) + "])"

    pages = []
    bundles = []
    for first in range(0, len(rows), 48):
        num = len(pages)
        module = f"TerminalFarPage{num:02}"
        pages.append(module)
        items = []
        for left, near, _, need in rows[first:first+48]:
            assert near.bit_count()+need == 20
            items.append(f"(⟨{left},{near},{need}⟩, {tree()})")
        name = f"cases{num:02}"
        lines = ["import TerminalFar", "", f"namespace {NS}",
                 "open Erdos142Interval90.PhysicalDecision",
                 "set_option maxHeartbeats 0", "set_option maxRecDepth 131072",
                 "private def rows : List (Context × Certificate) := [",
                 ",\n".join(items)+"]", "",
                 f"def {name} := rows.map Prod.fst",
                 f"theorem {name}_safe : SafeList {name} := safe_cases (good_of_all (rows := rows) (by decide +kernel))",
                 f"end {NS}", ""]
        (build/(module+".lean")).write_text("\n".join(lines),encoding="utf-8",newline="\n")
        bundles.append((name,name+"_safe"))
    assert nodes == 9153 and index == len(binary)
    while len(bundles) > 1:
        layer = []
        for i in range(0,len(bundles),2):
            if i+1 == len(bundles):
                layer.append(bundles[i])
            else:
                a,x = bundles[i]
                b,y = bundles[i+1]
                layer.append((f"({a}++{b})",f"(append_safe {x} {y})"))
        bundles = layer
    cases,proof = bundles[0]
    final = [*(f"import {name}" for name in pages), "", f"namespace {NS}",
             f"def terminalCases : List Context := {cases}",
             f"theorem all_terminal_cases : SafeList terminalCases := {proof}",
             "theorem terminal_right_upper {r : Context} (mem : r ∈ terminalCases) : Safe r := all_terminal_cases r mem",
             "#print axioms terminal_right_upper", f"end {NS}", ""]
    (build/"TerminalFarResults.lean").write_text("\n".join(final),encoding="utf-8",newline="\n")
    return pages+["TerminalFarResults"]
