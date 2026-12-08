"""Replay the original and corrected H2 mask-support proof with stock Lean 4.33.1."""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TARGET = next((HERE / "proofs").glob("*.lean"))
ORIGINAL = HERE.parent.parent / "portable-h2" / TARGET.name
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DECL = "OMA.Erdos142P22.Erdos142Interval90.ImplicitTwelve.supported"
AUDIT = f"'{DECL}' depends on axioms: [propext, Classical.choice, Quot.sound]"


def physical_module(path, expected_digest):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected_digest
    lines = data.decode().splitlines(keepends=True)
    first = lines.index("namespace OMA.Erdos142P22\n")
    availability = lines.index("end FourTermInterval.AvailabilityCatalogue\n") + 1
    start = lines.index("namespace Erdos142Interval90.ImplicitTwelve\n")
    end = next(i for i in range(start, len(lines)) if lines[i].startswith("def layout "))
    return ("import Std\nnoncomputable section\n" + "".join(lines[first:availability])
            + "".join(lines[start:end])
            + "\n#print axioms supported\nend Erdos142Interval90.ImplicitTwelve\nend OMA.Erdos142P22\n")


def main():
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True)
    assert "4.33.1" in version and COMPILER in version, version
    with tempfile.TemporaryDirectory() as work:
        for name, path, digest in [
            ("Original", ORIGINAL, "d408084335f536e9cb8265f845af4f358e47ca9772fd7b2801791955f367b0ad"),
            ("Patched", TARGET, "28dee78f9933f8f2ded86cff8c9164da240933a624010344389ad19d938db7c2"),
        ]:
            source = Path(work) / (name + ".lean")
            source.write_text(physical_module(path, digest))
            result = subprocess.run([lean, "-DwarningAsError=true", source.name], cwd=work,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
            print(result.stdout, end="")
            if name == "Original":
                assert result.returncode != 0 and "error: unsolved goals" in result.stdout
                assert "1237940039285380274899124223" in result.stdout
            else:
                assert result.returncode == 0 and result.stdout.strip() == AUDIT


if __name__ == "__main__":
    main()
