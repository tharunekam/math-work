"""Verify the physical stabilizer theorem using the existing stock module checker."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path

ws = Path(os.environ["GITHUB_WORKSPACE"])
here = Path(__file__).resolve().parent
grader = here.parents[1] / "certificates" / "cocircular-two-thirds" / "aggregate" / "grade.py"
expected = "524e41f3bfc574f38b00218ea0d0990cde31d05b4dde98e5a9b5a0a45ef9e189"
if hashlib.sha256(grader.read_bytes()).hexdigest() != expected:
    raise ValueError("Frozen stock grader SHA-256 mismatch")
spec = importlib.util.spec_from_file_location("stock_circle_grade", grader)
stock = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stock)
stock.HERE = here
stock.MAN = json.loads((here / "manifest.json").read_text())
stock.MOD = {row["module"]: row for row in stock.MAN["modules"]}
stock.EXPECTED = dict(stock.MAN["extra_exports"])
stock.EXPECTED[stock.MAN["endpoint"]] = stock.MAN["required_final_axiom_reports"]
stock.prepare()
order = stock.order_for([stock.MAN["endpoint"], "CircleKneserBudget"])
if len(order) != len(stock.MOD) or len(set(order)) != len(stock.MOD):
    raise ValueError("Unexpected physical theorem dependency closure")
for name in order:
    stock.compile_one(name)
stock.checkpoint()
rows = [stock.record(n) for n in order]
passed = all(r is not None and r["status"] == "passed" for r in rows)
output = {
    "status": "VERIFIED_COMPLETE" if passed else "INCOMPLETE",
    "source": stock.MAN["endpoint_source"],
    "manifest_sha256": stock.sha(here / "manifest.json"),
    "grader_sha256": expected,
    "driver_sha256": stock.sha(Path(__file__)),
    "native_provenance": json.loads((stock.DATA / "provenance.json").read_text()),
    "required_declarations": stock.EXPECTED,
    "passed": [n for n,r in zip(order,rows) if r and r["status"] == "passed"],
    "failed": [n for n,r in zip(order,rows) if r and r["status"] == "failed"],
    "blocked": [n for n,r in zip(order,rows) if not r or r["status"] == "blocked"],
}
stock.writej(stock.DATA / "verdict.json", output)
print("FINAL", output["status"], "positive", len(output["passed"]), "direct failures", output["failed"], flush=True)
raise SystemExit(0 if passed else 1)
