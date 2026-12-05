"""Check Rokicki and Dogon's four published coordinate archives against their metadata."""

from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from io import BytesIO
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys
from urllib.request import Request, urlopen
from zipfile import ZipFile

BASE = "https://cube20.org/golomb/"
HERE = Path(__file__).resolve().parent
SELECT = (606, 1312, 2046)


def download(name):
    with urlopen(Request(BASE + name, headers={"User-Agent": "Mozilla/5.0"}), timeout=120) as response:
        return response.read()


def extract(archive):
    with ZipFile(BytesIO(archive)) as zipped:
        (name,) = zipped.namelist()
        return zipped.read(name)


def digest(data):
    return sha256(data).hexdigest()


def group(index, binary):
    suffix = f"{index:02d}"
    name = "golomb-all-" + suffix
    local = HERE / name
    metadata_archive = local.read_bytes() if local.exists() else download(name)
    metadata = {}
    for line in extract(metadata_archive).splitlines():
        n, length, kind, q, multiplier = line.split()
        metadata.setdefault(int(n), []).append((int(length), kind.decode(), int(q), int(multiplier)))
    coord_name = "rulers-all-" + suffix + ".zip"
    coord_archive = download(coord_name)
    raw = extract(coord_archive)
    selected = {}
    for line in raw.splitlines(keepends=True):
        header, coords = line.split(b":")
        n, length = map(int, header.split())
        if n not in SELECT:
            continue
        marks = list(map(int, coords.split()))
        assert len(marks) == n and marks[0] == 0 and marks[-1] == length
        (HERE / f"ruler-{n}.txt").write_bytes(line)
        selected[n] = {"header_length": length, "first": marks[0], "last": marks[-1],
                       "line_sha256": digest(line), "translated_width": length+1,
                       "root": isqrt(length)+1, "surplus": n-isqrt(length)-1,
                       "distinct_positive_differences": n*(n-1)//2,
                       "metadata": metadata[n]}
    result = subprocess.run([binary], input=raw, capture_output=True, check=True)
    assert not result.stderr
    rows = []
    for line in result.stdout.splitlines():
        n, length, checked = map(int, line.split())
        assert checked == n*(n-1)//2 and any(r[0] == length for r in metadata[n])
        rows.append((n, length, checked))
    assert {n for n, _, _ in rows} == set(metadata)
    print(f"{coord_name}: checked {len(rows)} rows", file=sys.stderr, flush=True)
    return (rows, selected, {"coordinate_url": BASE+coord_name, "zip_sha256":digest(coord_archive),
            "coordinate_file_sha256":digest(raw), "metadata_url":BASE+name,
            "metadata_zip_sha256":digest(metadata_archive), "metadata_rows":sum(map(len, metadata.values())),
            "coordinate_rows":len(rows), "checker_stdout_sha256":digest(result.stdout)})


def main():
    binary = str(Path(sys.argv[1]).resolve())
    with ThreadPoolExecutor(max_workers=4) as workers:
        groups = list(workers.map(lambda i: group(i, binary), range(4)))
    selected = {}
    records = {}
    for rows, chosen, _ in groups:
        for n, length, checked in rows:
            if n in records:
                assert records[n] == (length, checked)
            records[n] = (length, checked)
        selected.update(chosen)
    assert set(records) == set(range(5, 4000))
    assert set(selected) == set(SELECT)
    by_surplus = {}
    for n, (length, _) in sorted(records.items()):
        m = isqrt(length)+1
        by_surplus.setdefault(n-m, []).append([n,m,length])
    max_gain = max(by_surplus)
    assert max_gain == 16 and len(by_surplus[max_gain]) == 10
    first = {str(c): next(n for n, (l, _) in sorted(records.items()) if n-isqrt(l)-1>=c)
             for c in (12,13,14,15,16)}
    assert first == {"12":606,"13":833,"14":1312,"15":1601,"16":2046}
    shell_counts = {}
    for a in range(1,12):
        Y = 2**a
        counts = {}
        for gain in range(11,17):
            roots = {isqrt(L)+1 for n,(L,_) in records.items()
                     if Y <= isqrt(L)+1 < 2*Y and n-isqrt(L)-1 >= gain}
            if roots:
                counts[str(gain)] = len(roots)
        if counts:
            shell_counts[str(Y)] = counts
    out={"authors":["Tomas Rokicki","Gil Dogon"],"data_page":BASE,
         "archives":[g[2] for g in groups],"selected":selected,
         "number_of_sizes":len(records),"positive_differences_over_distinct_sizes":sum(v[1] for v in records.values()),
         "earliest_size_at_or_above_surplus":first,"maximum_surplus":max_gain,
         "maximizers_count_root_length":by_surplus[max_gain],"distinct_start_counts_by_shell_and_minimum_surplus":shell_counts}
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
