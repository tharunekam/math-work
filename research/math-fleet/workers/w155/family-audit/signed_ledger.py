"""Verify every public signed receipt from genesis and extract two registered problem families."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from time import sleep
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen
import json

SITE = "https://www.lefttosolve.com/api/receipts"
PREFIXES = ("Erdos373.erdos_373", "opg-exact-colorings-of-graphs")

def get(after, limit):
    url = f"{SITE}?after={after}&limit={limit}"
    for attempt in range(4):
        try:
            with urlopen(Request(url, headers={"User-Agent":"Public signed mathematics receipt verification"}), timeout=45) as reply:
                return json.load(reply)
        except (HTTPError, URLError, TimeoutError):
            if attempt == 3:
                raise
            sleep(2 ** attempt)

def main():
    head = get(0,1)["head"]
    end = head["seq"]
    def page(after):
        size = min(1000,end-after)
        rows = get(after,size)["receipts"]
        assert len(rows) == size, (after, size, len(rows))
        return rows
    families = {p:[] for p in PREFIXES}
    prior = "0" * 64
    seq = 0
    with ThreadPoolExecutor(max_workers=4) as pool:
        for rows in pool.map(page,range(0,end,1000)):
            for row in rows:
                seq += 1
                atoms = row["line"].split()
                digest = sha256(row["line"].encode()).hexdigest()
                assert atoms[0] == "r1" and seq == int(atoms[1]) == row["seq"]
                assert row["entryHash"] == digest and atoms[-1] == prior
                prior = digest
                dirname, _, name = atoms[4].partition("/")
                for family in PREFIXES:
                    if dirname in ("proofs","reductions","statements") and name.startswith(family + "."):
                        families[family].append(row)
    assert seq == end and prior == head["hash"]
    result = {"as_of":datetime.now(timezone.utc).isoformat(),"head":head,"families":families}
    Path("signed-family-census.json").write_text(json.dumps(result,indent=2) + "\n")
    print("Verified every record from genesis", end, prior, flush=True)
    for name, rows in families.items():
        print(name,len(rows))
        for r in rows:
            print(*r["line"].split()[1:6])


if __name__ == "__main__":
    main()
