"""Read the full standalone Lean source and replay the advice its root theorem uses."""

import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import re

from audit_cover import audit, check


def read_advice(source):
    arrays = {}
    array_pattern = r"^private def rows(\d+) : Array Advice := #\[\n(.*?)\n\]$"
    for number, body in re.findall(array_pattern, source, re.MULTILINE | re.DOTALL):
        number = int(number)
        check(number not in arrays, "duplicate Lean array declaration")
        rows = []
        for line in body.splitlines():
            row = re.fullmatch(r"  ⟨([\d,()\[\]]+)⟩,?", line)
            check(row is not None, "unrecognized array row")
            rows.append(ast.literal_eval("(" + row[1] + ")"))
        arrays[number] = rows
    check(bool(arrays), "no Lean data arrays found")
    header = re.search(r"private def advice \(i : ℕ\) : Advice :=\n  match i / (\d+) with\n"
                       r"(.*?)\n  \| _ => default", source, re.DOTALL)
    check(header is not None, "unrecognized Lean array dispatcher")
    width = int(header[1])
    ranges = {}
    for line in header[2].splitlines():
        hit = re.fullmatch(r"  \| (\d+) => rows(\d+)\[i % (\d+)\]\?\.getD default", line)
        check(hit is not None, "unrecognized Lean array projection")
        quotient, index, modulus = map(int, hit.groups())
        check(quotient not in ranges and modulus == width, "inconsistent Lean array projection")
        ranges[quotient] = arrays[index]
    keys = set(range(len(ranges)))
    check(set(arrays) == set(ranges) == keys, "missing or superfluous array range")
    check(all(len(ranges[n]) == width for n in keys if n != max(keys)),
          "nonterminal array range has wrong width")
    check(0 < len(ranges[max(keys)]) <= width, "terminal array range has wrong width")
    return [row for q in sorted(keys) for row in ranges[q]]


def verify(path):
    raw = path.read_bytes()
    source = raw.decode()
    rows = read_advice(source)
    stats = audit(rows)
    depths = {}
    for i in reversed(range(len(rows))):
        children = [code // 2 for _, code in rows[i][2] if code % 2 == 0]
        depths[i] = 1 + max((depths[c] for c in children), default=0)
    root = re.search(r"private theorem whole : checkTree advice (\d+) 0 1 \[\] = true := by\s+"
                     r"decide \+kernel", source)
    ending = re.search(r"theorem OMA\.solution : OMA\.R_Erdos64_erdos_64_R4_H1_R1_H1_R1\.H1"
                       r" :=\s+W141\.completeOfTree W141\.advice (\d+) W141\.whole\s*\Z", source)
    check(root and ending and int(root[1]) == int(ending[1]) == depths[0],
          "the submitted root uses different advice or recursion fuel")
    return {"source_sha256": sha256(raw).hexdigest(), "source_bytes": len(raw),
            "root_fuel": depths[0], **stats, "lean_kernel_checked": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    text = json.dumps(verify(args.source), indent=2) + "\n"
    print(text, end="")
    if args.receipt:
        args.receipt.write_text(text)
