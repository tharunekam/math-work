"""Use the original Linux stock checker for the independently reflected W382 H3 proof."""
import importlib.util
import hashlib
import json
import subprocess
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
EVIDENCE = Path.cwd() / "evidence"
ORIGINAL = EVIDENCE / "verification/oma-publication/evidence/20261208-w382-h3-kernel/packed-visit/check-registered-current-linux.py"
specification = importlib.util.spec_from_file_location("w382_stock_checker", ORIGINAL)
stock = importlib.util.module_from_spec(specification)
specification.loader.exec_module(stock)
case = json.loads((HERE / "stock-case.json").read_text())
stock.BASE = case["base"]

if __name__ == "__main__":
    if sys.argv[1] == "prepare":
        stock.OUT.mkdir(exist_ok=True)
        assert (EVIDENCE / case["source"]).stat().st_size == case["source_bytes"]
        (stock.OUT / "needed.json").write_text(json.dumps([case], indent=2) + "\n")
        stock.prepare()
    elif sys.argv[1] == "lint":
        path = stock.CANON / case["path"]
        source = (EVIDENCE / case["source"]).read_bytes()
        assert len(source) == case["source_bytes"] <= 512 * 1024
        assert hashlib.sha256(source).hexdigest() == case["sha256"]
        assert stock.git("hash-object", "--stdin", data=source) == case["blob"]
        assert not stock.git("ls-tree", case["base"], "--", case["path"])
        command = [sys.executable, "-I", "tools/lint.py", case["path"], "data/catalog.json"]
        path.parent.mkdir(exist_ok=True)
        with path.open("xb") as target:
            target.write(source)
        try:
            result = subprocess.run(command, cwd=stock.CANON, capture_output=True)
        finally:
            path.unlink()
        record = {"blob": case["blob"], "sha256": case["sha256"], "bytes": len(source),
                  "base": case["base"], "linter": stock.git("rev-parse", case["base"] + ":tools/lint.py"),
                  "command": command, "exit": result.returncode,
                  "stdout": result.stdout.decode(), "stderr": result.stderr.decode()}
        (stock.OUT / "stock-lint.json").write_text(json.dumps(record, indent=2) + "\n")
        print(json.dumps(record, sort_keys=True))
        sys.exit(result.returncode)
    elif sys.argv[1] == "H3":
        sys.exit(stock.run_case("H3"))
    else:
        raise ValueError("expected prepare, lint or H3")
