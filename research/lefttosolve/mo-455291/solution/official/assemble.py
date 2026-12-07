#!/usr/bin/env python3
"""Package the checked witness for the existing grp06 statement's official target."""
from hashlib import sha256
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOLUTION = HERE.parent
SOURCES = SOLUTION / "lean"
TARGET = "OMA.S_mo_455291"
FROZEN = "027787d50423536108e11c6824bf0f0cc8b477ab15e4d072cea7336432b96349"
PARTS = ("SavageData", "SavageReflection", "SavagePrefix", "SavageConcrete")


def section(name):
    source = (SOURCES / f"{name}.lean").read_text()
    lines = (line for line in source.splitlines() if not line.startswith("import "))
    body = "\n".join(lines).strip().replace(f"{TARGET}.Cert", "SavageGoCertificate")
    if name == "SavageConcrete":
        # The official linter accepts resource options only on a declaration.
        # Preserve every declaration body while reproducing the source's two
        # resource limits independently for each subsequent declaration.
        scoped, options, declarations = [], [], 0
        for line in body.splitlines():
            if line.startswith("set_option "):
                assert line in {"set_option maxRecDepth 16000", "set_option maxHeartbeats 0"}
                options.append(line)
                continue
            if options and re.match(r"^(?:private )?(?:def|theorem|instance)\b", line):
                scoped.extend(option + " in" for option in options)
                declarations += 1
            scoped.append(line)
        assert options == ["set_option maxRecDepth 16000", "set_option maxHeartbeats 0"]
        assert declarations > 100
        rewritten = "\n".join(scoped)
        without_options = lambda text: "\n".join(
            line for line in text.splitlines() if not line.startswith("set_option "))
        assert without_options(body) == without_options(rewritten)
        body = rewritten
    return f"section -- {name}\n{body}\nend\n"


def build():
    statement = (SOLUTION / "SourceStatement.lean").read_bytes()
    assert sha256(statement).hexdigest() == FROZEN
    text = (SOURCES / "SavageGo.lean").read_text()
    start = "theorem savageGoCycle : SourceTarget := by\n"
    end = "\ntheorem main : SourceTarget := savageGoCycle\n"
    assert text.count(start) == text.count(end) == 1
    proof = text.split(start)[1].split(end)[0].rstrip()
    parts = [
        "import OMAStatements.S_mo_455291\n",
        "/-! A reachable six-turn capture cycle on a 41 by 12 board.\n"
        "Statement formalization by @grp06, open-math-agents PR 182447.\n"
        "Proof by @tharunekam, math-work issue 159. -/\n",
        f"open {TARGET}\n",
        *(section(name) for name in PARTS),
        "open SavageGoCertificate SavageGoProof\n",
        f"theorem OMA.solution : type_of% @{TARGET}.main := by\n{proof}\n",
    ]
    return "\n".join(parts).encode()


if __name__ == "__main__":
    path = HERE / "proofs" / "mo-455291.lean"
    data = build()
    assert len(data) <= 524288
    path.write_bytes(data)
    print(f"{sha256(data).hexdigest()}  {path.name}  {len(data)} bytes")
