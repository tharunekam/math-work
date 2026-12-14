#!/usr/bin/env python3
"""Reproduce the pinned four numeric modules; no Lean acceptance is asserted."""

import hashlib
import json
import re
import sys
from pathlib import Path

PACKAGE = Path(__file__).resolve().parent
CORE_SHA = "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"
NAMES = ["ordinary" + str(i) for i in range(22)] + ["sixHoles0", "sixHoles1"]
LENGTHS = [40] * 21 + [9, 40, 33]
CONSTANTS = (
  (
    "0x100000000000000000000000000",
    "0xb7b7bd777bef7d5a37db6b5b00"
  ),
  (
    "0x20000000000000000000000000",
    "0x1dbdebbbddef7d5a37db6b5b00"
  ),
  (
    "0x8000000000000000000000",
    "0x6ef77bdf568ed7db6b5b00"
  ),
  (
    "0x8000000000000000000000000000000000000",
    "0x55b6ed1d6d1b7b7bd777bef7d5a37db6b5b00"
  ),
  (
    "0x1000000000000000000000000",
    "0xef5ddeef7bead1d7db6b5b00"
  ),
  (
    "0x1000000000000",
    "0xbedb5f56ed00"
  ),
  (
    "0x2000000000",
    "0x1edbab5b00"
  ),
  (
    "0x10000000000",
    "0xfb6fab5b00"
  ),
  (
    "0x80000000000000000000000",
    "0x776f7bead1db5dedbab5b00"
  ),
  (
    "0x4000000000000",
    "0x2fb6d6beaed00"
  ),
  (
    "0x200000000000000000000000000000000",
    "0x146dedef5ddefbdf57501bedb5f56ed00"
  ),
  (
    "0x200000000000000000000000000000000000",
    "0x1febd5ddbefb7aeef77bdf568ed7db6b5b00"
  ),
  (
    "0x40000000000000000000000",
    "0x3df77bead1f6bfedbab5b00"
  ),
  (
    "0x4000000000000000000000000000000000000",
    "0x3dfdef7fd8ff7dff6ffbd5a0f5fbbebab5b00"
  ),
  (
    "0x8000000000000000000",
    "0x37bdf568ed7db6b5b00"
  ),
  (
    "0x800000000000000000000000000000",
    "0x7bfafeddeedef7d5a3b6bedbab5b00"
  ),
  (
    "0x40000000000",
    "0x37ddbab5b00"
  ),
  (
    "0x80000000000000",
    "0x5f6dad7d5f6d00"
  ),
  (
    "0x4000000000000000000000000000000000000",
    "0x3d7abbb7df7d7af6ef77bdf568ed7db6b5b00"
  ),
  (
    "0x10000000000000",
    "0xff6dd5f56ed00"
  ),
  (
    "0x10000000000000000000000000000000000",
    "0xbabbb7bd777bbdefaba80ebedb5f56ed00"
  ),
  (
    "0x800000000000000000000000000000",
    "0x76f7aeef77bdf57501bedb5f56ed00"
  ),
  (
    "0x2000000000000",
    "0x17ddbebab5b00"
  ),
  (
    "0x80000000000000000000000000",
    "0x3bddef7d5d4076bedb5f56ed00"
  ),
  (
    "0x400000000000000000000000000000000000000000000000",
    "0x2bfffeffffaadb768ed6d1b7b7bd777bef7d5a37db6b5b00"
  )
)
EXPECTED = {
    "PureNumericDefault.lean": CORE_SHA,
    "NumericSuffixB3e8.lean": "5be83e8470e391b0561a35a36c2af2ab2850980707e1e68a9e494f853051a9ac",
    "NumericSuffixContractsB3e8.lean": "1d9de835c5e6020f35686b247c86819e225148533f4757f704abbbda29fa35ca",
    "NumericSuffixTablesB3e8.lean": "db9de75a2bfd9b31b96675c68a82bb625c85e534985aded5fc508f9e46231570",
    "NumericSuffixTableContractsB3e8.lean": "cc37e07f028aa02cc1dc1735a26501c2ae35c7fa1eba8d6c47f3ac0c89266ae5",
}


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    need(len(sys.argv) == 2, "usage: regenerate.py OUTPUT_DIRECTORY")
    core = (PACKAGE / "sources/PureNumericDefault.lean").read_bytes()
    need(hashlib.sha256(core).hexdigest() == CORE_SHA, "immutable original core binding")
    found = list(re.finditer(
        r"(?m)^def\s+(ordinary\d+|sixHoles\d+)\s*:\s*List Nat\s*:=\s*\[([^\]]*)\]",
        core.decode("utf-8")))
    need([m[1] for m in found] == NAMES, "24 original tables")
    constants = [(int(p, 16), int(c, 16)) for p, c in CONSTANTS]
    for p, c in constants:
        need(p >= 128 and p & (p - 1) == 0 and c % 128 == 0 and 0 <= c < p,
             "invalid decoder constants")
    tables = []
    for match, count in zip(found, LENGTHS):
        literals = [s.strip() for s in match[2].split(",") if s.strip()]
        need(len(literals) == count, "original partition length")
        expressions = []
        for literal in literals:
            need(re.fullmatch(r"0x[0-9a-f]+", literal) is not None, "original hexadecimal literal")
            n = int(literal, 16)
            r = n % 128
            best = literal
            for index, (p, c) in enumerate(constants):
                if n % p != c + r:
                    continue
                a = (n // p) * 128 + r
                need((a // 128) * p + c + a % 128 == n, "exact decoder identity")
                candidate = "c" + str(index) + " " + hex(a)
                if len(candidate) < len(best):
                    best = candidate
            expressions.append(best)
        tables.append((match[1], literals, expressions))

    definitions = "import Init\n\nnamespace E1052H3B3e8.NumericSuffix\n"
    definitions += "".join(
        "def c" + str(i) + "(n:Nat):Nat:=n/128*" + p + "+" + c + "+n%128\n"
        for i, (p, c) in enumerate(CONSTANTS))
    definitions += "\nend E1052H3B3e8.NumericSuffix\n"

    scalar = "import NumericSuffixB3e8\n\nnamespace E1052H3B3e8.NumericSuffix.Contracts\n"
    encoded = "import NumericSuffixB3e8\n\nnamespace E1052H3B3e8.NumericSuffix.Tables\n"
    table_proofs = ("import PureNumericDefault\nimport NumericSuffixContractsB3e8\n"
                    "import NumericSuffixTablesB3e8\n\n"
                    "namespace E1052H3B3e8.NumericSuffix.TableContracts\n")
    table_proofs += """private theorem congrArg2 {α β γ : Type} (f : α → β → γ)
    {a b : α} {c d : β} (hab : a = b) (hcd : c = d) :
    f a c = f b d := by
  cases hab
  cases hcd
  rfl

"""
    first = 0
    for name, literals, expressions in tables:
        encoded += "def " + name + ":List Nat:=[" + ",".join(expressions) + "]\n"
        for index, (literal, expression) in enumerate(zip(literals, expressions), first):
            scalar += ("theorem r" + str(index) + ":(" + expression + ":Nat)=" +
                       literal + ":=by decide +kernel\n")
        term = "rfl"
        for index in reversed(range(first, first + len(literals))):
            term = "congrArg2 List.cons Contracts.r" + str(index) + " (" + term + ")"
        table_proofs += ("theorem " + name + "_exact:Tables." + name +
                         "=WitegNumericInstructions." + name + ":=\n  " + term + "\n")
        first += len(literals)
    need(first == 922, "exact scalar coverage")
    scalar += ("end E1052H3B3e8.NumericSuffix.Contracts\n"
               "#print axioms E1052H3B3e8.NumericSuffix.Contracts.r0\n"
               "#print axioms E1052H3B3e8.NumericSuffix.Contracts.r921\n")
    encoded += "end E1052H3B3e8.NumericSuffix.Tables\n"
    table_proofs += "end E1052H3B3e8.NumericSuffix.TableContracts\n"
    table_proofs += "".join("#print axioms E1052H3B3e8.NumericSuffix.TableContracts." +
                            name + "_exact\n" for name in NAMES)
    outputs = {"PureNumericDefault.lean": core,
               "NumericSuffixB3e8.lean": definitions.encode(),
               "NumericSuffixContractsB3e8.lean": scalar.encode(),
               "NumericSuffixTablesB3e8.lean": encoded.encode(),
               "NumericSuffixTableContractsB3e8.lean": table_proofs.encode()}
    output = Path(sys.argv[1]).resolve()
    need(not output.is_symlink(), "output directory must not be a symbolic link")
    output.mkdir(parents=True, exist_ok=True)
    hashes = {}
    for name, data in outputs.items():
        actual = hashlib.sha256(data).hexdigest()
        need(actual == EXPECTED[name], "regeneration differs: " + name)
        path = output / name
        need(not path.is_symlink(), "output file must not be a symbolic link")
        need(not path.exists() or path.read_bytes() == data, "refusing to overwrite differing source: " + name)
        path.write_bytes(data)
        hashes[name] = {"bytes": len(data), "sha256": actual}
    print(json.dumps({"status": "EXACT_SOURCE_REPRODUCED_ONLY", "sources": hashes,
                      "identities_verified_by_Lean": False,
                      "full_H3_proof": False, "stock_verdict": None}, indent=2))


if __name__ == "__main__":
    main()
