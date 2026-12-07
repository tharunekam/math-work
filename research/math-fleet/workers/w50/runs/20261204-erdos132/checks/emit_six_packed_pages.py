"""Stream the signed six-colour primary banks to stock-kernel pages in source order."""
import argparse
import gzip
import hashlib
import json
import math
from pathlib import Path

BANKS = {
    5: ("d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a", 5),
    6: ("64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab", 395868),
    7: ("c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3", 10034),
}
PRIMES = (2, 3, 5, 7, 11, 13)


def digest_file(path):
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            sha.update(block)
    return sha.hexdigest()


def lean_list(values):
    return "[" + ",".join(values) + "]"


def lean_pair(a, b):
    return f"({a},{b})"


def certificate(row):
    pattern, terms = row["pattern"], []
    word = sum(c << (3 * j) for j, c in enumerate(pattern))
    factors = []
    for ids, exp in row["product"]:
        assert exp >= 1 and len(ids) in (1, 2)
        assert all(0 <= k < 6 for k in ids) and len(set(ids)) == len(ids)
        factors.extend([lean_pair(ids[0], ids[1] + 1 if len(ids) == 2 else 0)] * exp)
    assert len(factors) in (3, 4, 5) and row["scale"] != 0
    for base, rows, cols, polynomial in row["terms"]:
        sites = [base, *rows, *cols]
        assert len(rows) == len(cols) == 3 and all(0 <= v < row["n"] for v in sites)
        code = sum(v << (4 * j) for j, v in enumerate(sites))
        monomials = []
        for coeff, powers in polynomial:
            assert len(powers) == 6 and all(isinstance(e, int) and e >= 0 for e in powers)
            index = math.prod(prime ** exponent for prime, exponent in zip(PRIMES, powers))
            monomials.append(lean_pair(index, coeff))
        terms.append(lean_pair(code, lean_list(monomials)))
    return ("{word:=" + str(word) + ",scale:=" + str(row["scale"]) + ",factors:=" +
            lean_list(factors) + ",terms:=" + lean_list(terms) + "}")


def write_page(directory, n, pg, first, records):
    name = f"SixBankN{n}Page{pg:05d}"
    ids = [line_number for line_number, _, _ in records]
    rows = [certificate(row) for _, _, row in records]
    encoded = ",\n  ".join(rows)
    checked = f"""import SixBankCore

namespace Erdos132.SixPacking.Bank.{name}
open Erdos132.ReflectedPattern (Certificate)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rows : List Certificate := [
  {encoded}]

theorem checked : pageChecked {n} rows = true := by decide +kernel
#print axioms checked
end Erdos132.SixPacking.Bank.{name}
"""
    physical = f"""import {name}
import SixBankGeometry

namespace Erdos132.SixPacking.Bank.{name}
open Erdos132.ReflectedPattern (Certificate)
open Erdos132.PatternRestriction (Realizable)

theorem all_impossible (s : Certificate) (hs : s ∈ rows) :
    ¬Realizable (Physical.label (n:={n}) (k:=6) s.word) := excludes_mem checked s hs
#print axioms all_impossible
end Erdos132.SixPacking.Bank.{name}
"""
    numeric_path = directory / (name + ".lean")
    physical_path = directory / (name + "Physical.lean")
    numeric_path.write_bytes(checked.encode())
    physical_path.write_bytes(physical.encode())
    return {
        "page": pg, "first_selected_index": first, "last_selected_index": first + len(rows) - 1,
        "primary_lines_zero_based": ids, "source_lines_sha256": hashlib.sha256(
            b"".join(line for _, line, _ in records)).hexdigest(),
        "numeric_module": name, "numeric_source_sha256": digest_file(numeric_path),
        "physical_module": name + "Physical", "physical_source_sha256": digest_file(physical_path),
    }


def emit(source, dest, n, page_size, first_page, page_count):
    expected_sha, count = BANKS[n]
    assert page_size > 0 and first_page >= 0 and (page_count is None or page_count > 0)
    assert digest_file(source) == expected_sha, "source bytes differ from the signed primary bank"
    dest.mkdir(parents=True, exist_ok=True)
    last = None if page_count is None else first_page + page_count
    selected = 0
    selected_hash = hashlib.sha256()
    pages, pending = [], []
    opener = gzip.open if n > 5 else open
    with opener(source, "rb") as stream:
        for number, line in enumerate(stream):
            row = json.loads(line)
            if row["n"] != n:
                continue
            assert len(row["pattern"]) == n * (n - 1) // 2
            colours = set(row["pattern"])
            if len(colours) != 6:
                continue
            assert colours == set(range(6))
            selected_hash.update(line)
            page, offset = divmod(selected, page_size)
            if first_page <= page and (last is None or page < last):
                pending.append((number, line, row))
                if len(pending) == page_size:
                    pages.append(write_page(dest, n, page, selected - offset, pending))
                    pending = []
            selected += 1
    assert selected == count
    if pending:
        pages.append(write_page(dest, n, (selected - 1) // page_size,
                                selected - len(pending), pending))
    stop = min(count, (last * page_size) if last is not None else count)
    start = min(count, first_page * page_size)
    assert pages and sum(len(p["primary_lines_zero_based"]) for p in pages) == stop - start
    for pg, row in enumerate(pages, first_page):
        assert row["page"] == pg and row["first_selected_index"] == pg * page_size
    manifest = {
        "sites": n, "colours": 6, "source_sha256": expected_sha, "total_selected": selected,
        "all_selected_lines_sha256": selected_hash.hexdigest(), "page_size": page_size,
        "output_selected_interval": [start, stop], "pages": pages,
        "kernel_graded": False,
    }
    (dest / f"six-colour-n{n}-pages-{first_page}.json").write_text(
        json.dumps(manifest, indent=2) + "\n")
    print(f"{n} sites: wrote {stop-start} of {selected} verified source rows on {len(pages)} pages")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--sites", type=int, required=True, choices=sorted(BANKS))
    parser.add_argument("--page-size", type=int, default=32)
    parser.add_argument("--first-page", type=int, default=0)
    parser.add_argument("--page-count", type=int)
    args = parser.parse_args()
    emit(args.source, args.destination, args.sites, args.page_size, args.first_page, args.page_count)
