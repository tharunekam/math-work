"""Build a generated shared-row refutation one group of declarations at a time."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def write_chunks(source, build):
    head, section = source.split("\nsection\nvariable {v : Nat → Bool} (hf : Sat v)\ninclude hf\n", 1)
    body, tail = section.split("\nend\ntheorem refuted", 1)
    declarations = re.split(r"\n\n(?=(?:omit hf in\n)?theorem )", body.strip())
    files = ["Header"]
    (build / "Header.lean").write_text(head + "\nend W40Staged\n")
    for offset in range(0, len(declarations), 128):
        name = f"P{offset // 128:03}"
        prefix = (f"import {files[-1]}\nnamespace W40Staged\nopen W40Board\n"
                  "set_option maxRecDepth 8192\nset_option maxHeartbeats 3000000\n"
                  "section\nvariable {v : Nat → Bool} (hf : Sat v)\ninclude hf\n")
        (build / (name + ".lean")).write_text(prefix + "\n\n".join(declarations[offset:offset+128])
                                              + "\nend\nend W40Staged\n")
        files.append(name)
    (build / "Conclusion.lean").write_text(f"import {files[-1]}\nnamespace W40Staged\nopen W40Board\n"
                                          "set_option maxRecDepth 8192\ntheorem refuted" + tail)
    return files + ["Conclusion"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    args = parser.parse_args()
    raw = args.proof.read_bytes()
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as temp:
        build = Path(temp)
        env = {**os.environ, "LEAN_PATH": str(build)}
        foundational = [here.parent / "parallel" / (x + ".lean") for x in ("Board", "TreeRows")]
        foundational += [here / "ScalarSeed.lean"]
        for original in foundational:
            (build / original.name).write_bytes(original.read_bytes())
        stages = write_chunks(raw.decode(), build)
        for module in [p.stem for p in foundational] + stages:
            subprocess.run(["lean", "-j1", "-DElab.async=false", "--json", "-o",
                            module + ".olean", module + ".lean"], check=True, cwd=build, env=env)
        print(json.dumps({"sha256": hashlib.sha256(raw).hexdigest(), "compiled_stages": stages,
                          "exit_status": 0}))


if __name__ == "__main__":
    main()
