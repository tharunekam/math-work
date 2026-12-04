#!/usr/bin/env python3
"""Retrieve public FactorDB candidates; verify them with exact arithmetic.

FactorDB results are untrusted discovery input.  No assertion here relies
on its primality labels.  Only the requested modular conditions certify a
witness.  Raw responses and a compact audit are retained locally.
"""

from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import urllib.parse
import urllib.request

from search import QS, log, record_witness, stamp

HERE = Path(__file__).resolve().parent


def fetch(q):
    query = "2^" + str(2 * q) + "+1"
    url = "https://factordb.com/api?" + urllib.parse.urlencode({"query": query})
    with urllib.request.urlopen(url, timeout=30) as response:
        raw = response.read()
    (HERE / ("factordb-" + str(q) + ".json")).write_bytes(raw)
    data = json.loads(raw)
    factors = []
    for decimal, multiplicity in data.get("factors", []):
        r = int(decimal)
        pow_ok = pow(2, 2 * q, r) == r - 1
        candidate = {"digits": len(decimal), "multiplicity": multiplicity,
                     "r_mod_3": r % 3, "r_mod_5": r % 5, "pow_ok": pow_ok}
        if len(decimal) <= 100:
            candidate["r"] = r
        factors.append(candidate)
        if pow_ok and r % 3 == 2 and r % 5 != 0:
            t, rem = divmod(r - 1, 4 * q)
            if rem == 0:
                record_witness(q, t, r)
            else:
                witness = {"q": q, "r": r, "pow_residue": r - 1,
                           "r_mod_3": r % 3, "r_mod_5": r % 5,
                           "source": url, "verified_utc": stamp()}
                (HERE / ("witness-" + str(q) + ".json")).write_text(
                    json.dumps(witness, indent=2, sort_keys=True) + "\n", encoding="utf-8")
                log({"event": "witness_outside_progression", **witness})
    result = {"event": "factordb_candidates", "q": q, "source": url,
              "database_status": data.get("status"), "database_id": data.get("id"),
              "factors": factors}
    log(result)
    return result


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = {pool.submit(fetch, q): q for q in QS}
        for future in as_completed(futures):
            try:
                future.result()
            except Exception as error:
                log({"event": "factordb_error", "q": futures[future], "error": str(error)})
