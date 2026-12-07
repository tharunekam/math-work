#!/usr/bin/env python3
"""Copy a W84 project and install a paged 13-bit prime accessor in the copy."""
import argparse
from pathlib import Path
import re
import shutil

def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError("expected one occurrence of " + old[:50])
    return text.replace(old, new)

def branch(words, low, high, depth):
    if high - low == 1:
        return f"0x{words[low]:x}"
    mid = (low + high) // 2
    indent = " " * depth
    return (f"if j < {mid} then\n{indent}  {branch(words, low, mid, depth+2)}\n"
            f"{indent}else\n{indent}  {branch(words, mid, high, depth+2)}")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("modules", type=Path, help="original W9061584 module directory")
parser.add_argument("destination", type=Path, help="alternate W9061584 module directory")
args = parser.parse_args()
if args.modules.resolve() == args.destination.resolve():
    parser.error("use a separate output directory")
data = (args.modules / "SearchData.lean").read_text()
evaluator = (args.modules / "Evaluator.lean").read_text()
table = (args.modules / "PrimeTable.lean").read_text()
match = re.search(r"def primes : Array ℕ := #\[\s*([\d,\s]+)\s*\]", data)
if match is None:
    raise ValueError("expected an explicit prime array")
values = [int(x) for x in re.findall(r"\d+", match.group(1))]
if len(values) != 901 or values[-1] != 7001 or any(not 0 < p < 8192 for p in values):
    raise ValueError("unexpected prime table")
words = [sum(v << (13*j) for j, v in enumerate(values[i:i+16])) for i in range(0,len(values),16)]
if any(((words[i//16] >> (13*(i%16))) & 8191) != v for i,v in enumerate(values)):
    raise AssertionError("packed prime lookup failed to round trip")
record = ("structure PrimeTableData where\n  size : ℕ\n\n"
          "def primes : PrimeTableData := ⟨901⟩\n\n"
          "def primeLookupWord (j : ℕ) : ℕ :=\n"
          f"  if j = 0 then 0x{words[0]:x} else\n"
          f"  if j = 1 then 0x{words[1]:x} else\n"
          f"  {branch(words,2,len(words),2)}")
data = data[:match.start()] + record + data[match.end():]
evaluator = replace_once(evaluator, "def primeAt (i : ℕ) : ℕ := primes[i]?.getD 0",
    "def primeAt (i : ℕ) : ℕ :=\n"
    "  if i < primes.size then (primeLookupWord (i/16) >>> (13*(i%16))) % 8192 else 0")
table = replace_once(table, "simp [primeAt, Array.getElem?_eq_none h]",
    "simp [primeAt, show ¬ i < primes.size by omega]")
args.destination.mkdir(parents=True,exist_ok=True)
for source in args.modules.glob("*.lean"):
    shutil.copyfile(source, args.destination/source.name)
for filename, content in [("SearchData.lean",data),("Evaluator.lean",evaluator),("PrimeTable.lean",table)]:
    (args.destination/filename).write_text(content)
