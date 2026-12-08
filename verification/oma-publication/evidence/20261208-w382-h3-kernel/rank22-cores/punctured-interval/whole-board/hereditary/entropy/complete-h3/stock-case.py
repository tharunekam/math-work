"""Use the original Linux stock checker for the independently reflected W382 H3 proof."""
import importlib.util
import json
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
    elif sys.argv[1] == "H3":
        sys.exit(stock.run_case("H3"))
    else:
        raise ValueError("expected prepare or H3")
