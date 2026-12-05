"""Exercise the actual early-six selector from the production shell script."""
import os
from pathlib import Path
import subprocess
import tempfile

script = Path(__file__).with_name("early_six_shards.sh").read_text()
selector = script.split("mode=$1\n", 1)[1].split('packet="$GITHUB_WORKSPACE/', 1)[0]
selector = "mode=$1\n" + selector
cases = [
    ("parents", None, 0),
    ("parents", "leanprover/lean4:v4.33.1\n", 0),
    ("foundation", "leanprover/lean4:v4.33.1\n", 0),
    ("assemble", "leanprover/lean4:v4.33.1\n", 0),
    ("parents", "leanprover/lean4:v4.32.0\n", 1),
    ("foundation", None, 1),
    ("assemble", None, 1),
    ("foundation", "", 1),
    ("bad", None, 2),
]
for mode, contents, expected in cases:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        work = root / "outside"
        work.mkdir()
        if contents is not None:
            (root / "formal").mkdir()
            (root / "formal" / "lean-toolchain").write_text(contents)
        env = dict(os.environ, GITHUB_WORKSPACE=tmp,
                   ELAN_TOOLCHAIN="wrong-inherited-toolchain")
        result = subprocess.run(
            ["bash", "-euc", selector + '\n bash -c \'test "$ELAN_TOOLCHAIN" = leanprover/lean4:v4.33.1\'\n',
             "test", mode], cwd=work, env=env, capture_output=True, text=True)
        assert result.returncode == expected, (mode, contents, result.returncode, result.stderr)
        print(mode, repr(contents), result.returncode)
print("9 regression cases passed")
