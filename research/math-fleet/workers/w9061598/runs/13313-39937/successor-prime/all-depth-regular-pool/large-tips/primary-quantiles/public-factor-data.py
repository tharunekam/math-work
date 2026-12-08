"""Validate public factor data against the exact rank-five integers."""
from hashlib import sha256
from math import gcd
from pathlib import Path
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
import gzip
import json
import re
import time

OUT = Path("factor-data")
OUT.mkdir(exist_ok=True)
F = 1238926361552897
P = 93461639715357977769163558199606896584051237541638188580280321
Y = 2**3328 + 1
C = Y // ((2**256 + 1) * 13313 * 39937)
assert C * (2**256 + 1) * 13313 * 39937 == Y
TARGETS = {"Y": Y, "C": C, "A": (13313**64 + 1)//2, "B": (39937**64 + 1)//2, "F3": (F**8 + 1)//2}


def fetch(url):
    req = Request(url, headers={"User-Agent": "Erdos1052-public-factor-validation/1.0"})
    start = time.time()
    try:
        with urlopen(req, timeout=35) as response:
            data = response.read(64 * 1024 * 1024 + 1)
            assert len(data) <= 64 * 1024 * 1024
            return {"url": url, "final_url": response.url, "http": response.status,
                    "time_utc": start, "sha256": sha256(data).hexdigest(), "bytes": len(data)}, data
    except (HTTPError, OSError, TimeoutError) as exc:
        return {"url": url, "time_utc": start, "http": getattr(exc, "code", None),
                "error": str(exc), "public_response_verified": False}, b""


def store(name, value):
    (OUT/name).write_text(json.dumps(value, indent=2, sort_keys=True)+"\n", encoding="utf-8")


def factor_db():
    all_rows = {}
    for name, n in TARGETS.items():
        url = "https://factordb.com/api?" + urlencode({"query": str(n)})
        row, raw = fetch(url)
        if raw:
            (OUT/("factordb-"+name+".raw")).write_bytes(raw)
        try:
            assert row.get("http") == 200
            obj = json.loads(raw)
            factors = [(int(q), int(e)) for q, e in obj["factors"]]
            assert factors and all(1 < q <= n and 0 < e <= n.bit_length() for q, e in factors)
            assert len({q for q, _ in factors}) == len(factors)
            product = 1
            for q, e in factors:
                product *= q**e
                assert product <= n and n % (q**e) == 0
            assert product == n
            row.update({"public_response_verified": True, "id": str(obj["id"]),
                        "factor_db_status": obj["status"], "exact_product": True,
                        "factors": [[str(q), e] for q,e in factors],
                        "proper_divisors": [str(q) for q,e in factors if q < n]})
        except (AssertionError, ValueError, KeyError, TypeError) as exc:
            row.update({"public_response_verified": False,
                        "arithmetic_or_response_error": str(exc) or type(exc).__name__})
        store("factordb-"+name+".json",row)
        all_rows[name]=row
        print("FACTORDB",name,row.get("http"),row["public_response_verified"],row.get("factor_db_status"),
              row.get("proper_divisors"),flush=True)
        time.sleep(1)
    return all_rows


def brent():
    url = "https://maths-people.anu.edu.au/~brent/ftp/factors/factors.gz"
    row, raw = fetch(url)
    if not raw:
        store("brent.json", row)
        print("BRENT",row,flush=True)
        return row
    try:
        txt = gzip.decompress(raw).decode("ascii")
        nums = re.compile(r"(?<![0-9])[0-9]{10,}(?![0-9])")
        # A spelling such as a.n+ is metadata. Large factor tokens are checked
        # exactly by gcd even when they come from a different table entry.
        observed = set()
        hits = {k:{} for k in TARGETS}
        for lineno, line in enumerate(txt.splitlines(), 1):
            for token in nums.findall(line):
                m = int(token)
                observed.add(m)
                for key, n in TARGETS.items():
                    div = gcd(m,n)
                    if div == 1 or div == n:
                        continue
                    if str(div) not in hits[key]:
                        hits[key][str(div)] = {"token":token,"line_number":lineno,"line":line}
        row.update({"decompressed_sha256":sha256(txt.encode("ascii")).hexdigest(),
                    "line_count":len(txt.splitlines()), "distinct_long_tokens":len(observed),
                    "F8_controls":{"small":F in observed,"large":P in observed},
                    "hits":hits, "table_checked":True,
                    "both_F8_controls":F in observed and P in observed,
                    "format_prefix":txt.splitlines()[:5]})
    except (AssertionError, OSError, UnicodeError, ValueError) as exc:
        row.update({"table_checked":False,"error":str(exc)})
    store("brent.json",row)
    print("BRENT",row.get("http"),row.get("table_checked"),
          row.get("distinct_long_tokens"),row.get("F8_controls"),
          {k:list(v) for k,v in row.get("hits",{}).items()},flush=True)
    return row


if __name__ == "__main__":
    db=factor_db()
    archive=brent()
    store("summary.json",{"database_verified":[k for k,v in db.items() if v.get("public_response_verified")],
                          "archive_verified":archive.get("table_checked",False),
                          "identities":{k:{"digits":len(str(v)), "decimal_sha256":sha256(str(v).encode()).hexdigest()}
                                        for k,v in TARGETS.items()}})
