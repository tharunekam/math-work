"""Rebuild the four-sign instance and replay its trimmed LRAT certificate."""
import argparse
import hashlib
import importlib.util
import json
import lzma
from pathlib import Path
import subprocess
import tempfile

RETAINED = (
    (6, 7, 9, True),
    (3, 4, 5, False),
    (10, 11, 12, True),
    (7, 9, 10, True),
)
ENCODER_SHA = "03887dac4c514fde7831823732ecca023a97be2a55798d82d11fc65610de8da8"
INSTANCE_SHA = "4c24c8f89cee80e0940ad57c1979ef6ee9174e4c652281054df3f754e37efed3"
PACKED_SHA = "00d423b35df6a0dcb6a368a966b581dbeadd0a42ce0b95effb193f04dda22bb1"
TRACE_SHA = "afd50cf3fc832af5a841c645ae0a0b731593868842d050c485adb7b5cd94d18e"


def digest(contents):
    return hashlib.sha256(contents).hexdigest()


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    for name in ("encoder", "certificate", "lrat_check"):
        arg.add_argument(name, type=Path)
    args = arg.parse_args()
    if digest(args.encoder.read_bytes()) != ENCODER_SHA:
        raise ValueError("Unexpected geometric encoder")
    spec = importlib.util.spec_from_file_location("geometry", args.encoder)
    geometry = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(geometry)
    variables, original = geometry.instance()
    selected = [(key, clause) for key, clause in original
                if key[0] != "unit" or key[1:] in RETAINED]
    units = tuple(key[1:] for key, _ in selected if key[0] == "unit")
    if units != RETAINED or (len(variables), len(original), len(selected)) != (1040, 35751, 35748):
        raise ValueError("Geometric assumptions differ from the four-sign statement")
    cnf = (f"p cnf {len(variables)} {len(selected)}\n" +
           "".join(" ".join(map(str, clause)) + " 0\n" for _, clause in selected)).encode()
    packed = args.certificate.read_bytes()
    if digest(cnf) != INSTANCE_SHA or digest(packed) != PACKED_SHA:
        raise ValueError("Unexpected input or certificate")
    proof = lzma.decompress(packed)
    if digest(proof) != TRACE_SHA:
        raise ValueError("Unexpected decompressed trace")
    additions = hints = 0
    empty = False
    for line in proof.splitlines():
        values = tuple(map(int, line.split()))
        cut = values.index(0)
        if values[-1] != 0 or any(h <= 0 for h in values[cut + 1:-1]):
            raise ValueError("Expected an ordered RUP addition")
        additions += 1
        hints += len(values) - cut - 2
        empty = cut == 1
    if (additions, hints, empty) != (26594, 683318, True):
        raise ValueError("Expected complete trimmed derivation ending in the empty clause")
    with tempfile.TemporaryDirectory() as tmp:
        formula = Path(tmp) / "four-sign.cnf"
        formula.write_bytes(cnf)
        proc = subprocess.run([str(args.lrat_check.resolve()), str(formula), "/dev/stdin"],
                              input=proof, capture_output=True, check=True)
    stdout = proc.stdout.decode()
    if "c VERIFIED" not in stdout.splitlines() or "WARNING" in stdout or proc.stderr:
        raise ValueError(stdout + proc.stderr.decode())
    print(json.dumps(dict(retained_signs=units, variables=len(variables), input_clauses=len(selected),
                          encoder_sha256=ENCODER_SHA, cnf_sha256=INSTANCE_SHA,
                          xz_sha256=PACKED_SHA, lrat_sha256=TRACE_SHA, additions=additions,
                          ordered_hints=hints, final_clause_empty=empty,
                          checker_exit=proc.returncode, checker_stdout=stdout,
                          checker_stderr=proc.stderr.decode()), indent=2))


if __name__ == "__main__":
    main()
