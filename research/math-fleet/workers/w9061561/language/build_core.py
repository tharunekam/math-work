"""Regenerate the bounded-memory Lean certificates and their aggregate import."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

if __name__ == "__main__":
    subprocess.run([sys.executable, str(ROOT / "packed_kernel.py")], check=True)
    modules = ["PackedTransitions", *["PackedLayers" + str(k) for k in range(0, 28, 4)],
               "PackedRecurrence", "PackedGrowth", "AllLengths"]
    (ROOT / "CoreSuffixCertificate.lean").write_text(
        "prelude\n" + "".join("import " + module + "\n" for module in modules))
