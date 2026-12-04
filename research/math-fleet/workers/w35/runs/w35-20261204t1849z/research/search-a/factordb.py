#!/usr/bin/env python3
"""Read-only FactorDB query using https://factordb.com/api documentation."""
import json
import urllib.request
from pathlib import Path
from search import QS, verify_witness, record

root = Path(__file__).resolve().parent
request = [{"jsonrpc": "2.0", "id": q, "method": "get_factors",
            "params": {"target": {"expr": f"2^{2*q}+1"}}} for q in QS]
(root / "factordb-request.json").write_text(json.dumps(request, indent=2) + "\n")
req = urllib.request.Request("https://factordb.com/rpc",
                             data=json.dumps(request).encode(),
                             headers={"Content-Type": "application/json"})
try:
    with urllib.request.urlopen(req, timeout=45) as response:
        raw = response.read()
    (root / "factordb-response.json").write_bytes(raw)
    rows = json.loads(raw)
    if not isinstance(rows, list):
        rows = [rows]
    for row in rows:
        q = row["id"]
        result = row.get("result", {})
        record({"event": "database", "q": q, "status": result.get("status"),
                "error": row.get("error"), "factor_count": len(result.get("factors", []))})
        for factor in result.get("factors", []):
            base = str(factor["base"])
            if factor.get("tail") or len(base) != factor.get("digits", len(base)):
                continue
            r = int(base)
            record({"event": "database_factor", "q": q, "r": r, "mod3": r%3,
                    "mod5": r%5, "divides": (pow(2, 2*q, r)+1)%r == 0})
            if r % 3 == 2 and r % 5 != 0 and pow(2, 2*q, r) == r-1:
                witness = {"q": q, "r": r, "source": "https://factordb.com/rpc",
                           "checks": verify_witness(q, r)}
                (root / f"witness-{q}.json").write_text(json.dumps(witness, indent=2)+"\n")
                record({"event": "witness", **witness})
except Exception as exc:
    record({"event": "database_error", "error": f"{type(exc).__name__}: {exc}"})
    raise
