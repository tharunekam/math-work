#!/usr/bin/env python3
"""Generate sharded, pure kernel-decide certificates from deterministic census."""
import json,pathlib
HERE=pathlib.Path(__file__).resolve().parent
rows=json.loads((HERE/'rank8-certificates.json').read_text())['cases']
assert len(rows)==367
out=HERE/'generated';out.mkdir(exist_ok=True)
header="""import Init
/-! Concrete rank-eight table checks. Predicate adapted from W9061632 SmallTables.
    Enumeration completeness and arbitrary-label transport remain separate obligations. -/
namespace E19RankEightTables
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def tableOK (large : List Nat) (table : List (Nat × Nat)) : Bool := Id.run do
  let rows := table.map Prod.fst
  let present := large.all (fun m => rows.contains m)
  let pairs := (List.range 13).all fun i => (List.range i).all fun j =>
    let edge := 2 ^ i + 2 ^ j
    large.any (fun m => (m &&& edge) == edge) || rows.contains edge
  let valid := table.all fun a =>
    decide (a.2 < 13) && table.all fun b =>
      a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0
  return present && pairs && valid

"""
for start in range(0,len(rows),16):
    text=header
    for i,r in enumerate(rows[start:start+16],start):
        blocks=", ".join(map(str,r['large']))
        table=", ".join(f"({a}, {c})" for a,c in zip(r['all'],r['colors']))
        text+=f"private def b{i} : List Nat := [{blocks}]\n"
        text+=f"private def t{i} : List (Nat × Nat) := [{table}]\n"
        text+=f"theorem case{i}_verified : tableOK b{i} t{i} = true := by decide +kernel\n"
        text+=f"#print axioms case{i}_verified\n\n"
    (out/f"Rank8_{start:03}.lean").write_text(text+"end E19RankEightTables\n")
print(f"Generated {len(rows)} concrete certificates in {len(list(out.glob('*.lean')))} shards")
