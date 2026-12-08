"""Build the native Lean declarations and check their allowed axioms."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,check_output
import os,re

here = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")
assert "819816b2" in check_output([lean, "--version"], text=True)
inputs = [here.parent / "cyclic-12-classification" / "CyclicShadowNecessity.lean",
          here / "CyclicShadowSearch.lean", here / "CyclicTranslation.lean",
          *[here / f"EmptyShadow{i}.lean" for i in range(6)], here / "AllEmptyShadows.lean"]
with TemporaryDirectory() as tmp:
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp,env.get("LEAN_PATH")]))
    for source in inputs:
        out = Path(tmp) / (source.stem + ".olean")
        p = run([lean, "-j1", "-DElab.async=false", "--root", str(source.parent),
                 "-o", str(out), str(source)], env=env, check=True, text=True, capture_output=True)
        reports = re.findall(r"depends on axioms: \[([^\]]*)\]", p.stdout)
        assert reports and out.is_file()
        for row in reports:
            assert set(row.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
        print(source.stem, len(reports), "axiom audits", flush=True)
