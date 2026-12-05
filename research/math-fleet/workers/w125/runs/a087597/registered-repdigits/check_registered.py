"""Kernel-check the elementary repdigit classification in the original OMA set."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys


def main():
    tree, formal, results = (Path(x).resolve() for x in sys.argv[1:])
    base = "research/math-fleet/workers/w125/"
    runs = base + "runs/a087597/"
    sources = {
        "OMAStatements/S_oeis_a087597": runs + "catalogue-inputs/statements/oeis-a087597.lean",
        "TerminalDigits": base + "growth/repdigit-indices/TerminalDigits.lean",
        "DecimalRegistration": runs + "registered-repdigits/DecimalRegistration.lean",
        "RationalCenters": base + "growth/RationalCenters.lean",
        "SharpFamily": base + "growth/repdigit-indices/SharpFamily.lean",
        "SixNine": runs + "seven-repdigits/SixNine.lean",
        "Seven": runs + "seven-repdigits/Seven.lean",
        "RegisteredSeven": runs + "registered-repdigits/RegisteredSeven.lean",
    }
    pins = {
        "OMAStatements/S_oeis_a087597": "e2243da71d74f9d226d6259c76ccd6c236c9097fdce10708809a3e718b75855c",
        "TerminalDigits": "df7c4a379a1bb895bb5a241c137bf9cb347e38810e629c9bfa6a9fc9bcb61523",
        "RationalCenters": "3dbb31678379e4a62ed21df7fd4b8e5551f109a3a50e76bc5ff200799e88fb30",
        "SharpFamily": "4e6d745f16c1b2d090fa36b3a2fbb0368a36a2b8fb9032ba08aa996ac85aeb29",
    }
    compiled = []
    for name, path in sources.items():
        data = subprocess.check_output(["git", "-C", str(tree), "show", "HEAD:" + path])
        digest = hashlib.sha256(data).hexdigest()
        if name in pins:
            assert digest == pins[name], name
        source = formal / (name + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(data)
        obj = Path(".lake/build/lib/lean") / (name + ".olean")
        (formal / obj.parent).mkdir(parents=True, exist_ok=True)
        statement = name.startswith("OMAStatements/")
        cmd = ["lake", "env", "lean", "-j2"]
        if not statement:
            assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", data), name
            cmd += ["-DwarningAsError=true"]
        result = subprocess.run(cmd + ["-o", str(obj), name + ".lean"], cwd=formal,
                                capture_output=True, text=True)
        log = result.stdout + result.stderr
        print(log, flush=True)
        (results / (Path(name).name + ".log")).write_text(log)
        compiled.append(f"{digest} {result.returncode} {name}")
        (results / "registered-sources.txt").write_text("\n".join(compiled) + "\n")
        if result.returncode:
            raise SystemExit(result.returncode)
        if not statement:
            assert "warning:" not in log and "error:" not in log
            for group in re.findall(r"depends on axioms: \[([^\]]*)\]", log):
                assert set(group.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
    assert "'A087597.W125.TerminalDigits.registered_seven_complete' depends on axioms:" in log


if __name__ == "__main__":
    main()
