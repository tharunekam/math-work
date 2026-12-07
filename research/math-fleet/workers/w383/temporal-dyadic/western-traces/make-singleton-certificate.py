"""Emit exact intermediate rows and Lean terms that prove their values with rfl.

The arithmetic used to propose each literal runs outside the kernel. Lean checks
every segment independently against the preceding *proved* literal. An incorrect
bit in any proposed value prevents its equality proof from type-checking.
"""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
goals = {68, 666, 30198, 54703}
ages = sorted(set(range(512, max(goals) + 1, 512)) | goals)
group_size = 12
targets = [
    ("three_flip_endpoint", 666, "flips", -3, 6, 4),
    ("three_pair_endpoint", 68, "pairs", -3, 7, 3),
    ("six_flip_endpoint", 54703, "flips", -6, 8, 8),
    ("six_five_pair_example", 30198, "pairs", -6, 12, 5),
]
row, prior_age, prior_module = 1, 0, "SingletonSegment"
for index in range(0, len(ages), group_size):
    module = f"PackedRowBlock{index // group_size:02}"
    lines = [f"import {prior_module}", "", "namespace Rule30VerifiedRow",
             "open Rule30Packed (packed)", "open Rule30SingletonSegment (advance packed_add)", ""]
    if index == 0:
        lines += ["def row0 : Nat := 1", "theorem at0 : packed 0=row0 := rfl", ""]
    for age in ages[index : index + group_size]:
        count = age - prior_age
        for _ in range(count):
            row = (row << 2) ^ ((row << 1) | row)
        lines += [
            f"def row{age} : Nat := 0x{row:x}",
            "set_option maxRecDepth 160000 in", "set_option maxHeartbeats 24000000 in",
            f"theorem at{age} : packed {age}=row{age} := calc",
            f"  packed {age} = advance {count} (packed {prior_age}) := packed_add {prior_age} {count}",
            f"  _ = advance {count} row{prior_age} := congrArg (advance {count}) at{prior_age}",
            "  _ = _ := rfl", "",
        ]
        prior_age = age
    lines += ["end Rule30VerifiedRow", f"#print axioms Rule30VerifiedRow.at{prior_age}", ""]
    (out / f"{module}.lean").write_text("\n".join(lines))
    prior_module = module

lines = [f"import {prior_module}", "", "namespace Rule30SingletonWitness",
         "open Rule30Packed (packed)", "open Rule30SingletonSegment",
         "open Rule30SharpFlipTransfer (flips)", "open Rule30PairTransfer (pairs)",
         "open Rule30VerifiedRow", ""]
for name, age, kind, site, duration, value in targets:
    lines += [
        "set_option maxRecDepth 160000 in", "set_option maxHeartbeats 12000000 in",
        f"theorem {name} :",
        f"    {kind} packedState {age} ({site}) {duration}={value} ∧ {kind} packedState {age} 0 {duration}=0 := by",
        f"  rw [{kind}_at {age} row{age} at{age} ({site}) {duration},",
        f"      {kind}_at {age} row{age} at{age} 0 {duration}]",
        "  decide", "",
    ]
lines += ["end Rule30SingletonWitness", *[f"#print axioms Rule30SingletonWitness.{t[0]}" for t in targets], ""]
(out / "SingletonWitness.lean").write_text("\n".join(lines))
