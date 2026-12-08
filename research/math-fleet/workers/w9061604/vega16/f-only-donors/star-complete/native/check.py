"""Regenerate the finite coefficient checks and audit their Lean declarations."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def computed(label, expression):
    return (
        "import StarData\nnamespace W9061604StarKernel\n"
        "set_option maxRecDepth 250000\nset_option maxHeartbeats 0\n"
        f"theorem {label} : {expression} = true := by decide +kernel\n"
        "end W9061604StarKernel\n"
    )


def modules(source):
    for name in ("StarData", "StarEleven"):
        yield name, (source / f"{name}.lean").read_text()
    for tag, flag in (("upper", "true"), ("lower", "false")):
        label = tag + "Pre"
        yield "Star" + label, computed(label, f"prelim {flag} {tag}Cell")
        for i in range(11):
            label = f"{tag}R{i}"
            if tag == "upper" or i < 5:
                yield "Star" + label, computed(label, f"rowOK {flag} {tag}Cell {i}")
                continue
            imports = ["import StarEleven"]
            proofs = ["(by rfl)"] * i
            for j in range(i, 11):
                cell = f"lowerR{i}C{j}"
                name = f"StarlowerR{i}Cell{j}"
                expression = f"(decide (({j}:Nat) < {i}) || checkCoeff false lowerCell {i} {j})"
                yield name, computed(cell, expression)
                imports.append("import " + name)
                proofs.append(cell)
            joined = "\n".join(imports)
            yield "Star" + label, (
                f"{joined}\nnamespace W9061604StarKernel\n"
                f"theorem {label} : rowOK false lowerCell {i} = true :=\n"
                f"  allEleven (fun j => decide (j < {i}) || checkCoeff false lowerCell {i} j)\n"
                f"    {' '.join(proofs)}\nend W9061604StarKernel\n"
            )
    for name in ("StarKernel", "FreshStar"):
        yield name, (source / f"{name}.lean").read_text()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    options = parser.parse_args()
    executable = shutil.which(options.lean)
    if executable is None:
        parser.error("Lean executable missing")
    executable = str(Path(executable).resolve())
    source = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as temporary:
        destination = Path(temporary)
        environment = {**os.environ, "LEAN_PATH": str(destination)}
        for name, text in modules(source):
            (destination / f"{name}.lean").write_text(text, encoding="utf-8")
            command = [executable, "-j1", "-s", "65536", "-t0"]
            if name != "FreshStar":
                command.extend(["-o", f"{name}.olean"])
            subprocess.run([*command, f"{name}.lean"], cwd=destination, env=environment, check=True)
            print(hashlib.sha256(text.encode()).hexdigest(), f"{name}.lean", flush=True)


if __name__ == "__main__":
    main()
