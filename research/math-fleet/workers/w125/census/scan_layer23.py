"""Compare independent A087597 enumerators on an inclusive shard, reusing prior wide-only windows."""
import argparse
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path
from scan import INDEPENDENT_BLOB, WIDE_BLOB, scan, source, witness

ARCHIVE_SHA256 = "235008a21c6ee6f83d9f686aefaae7f16e1d813824adb48879e3dce0849ac003"
LAST_INDEX = 447213595499

def build(work):
    wide = source("extended-census/search_wide.cpp", WIDE_BLOB)
    second = source("independent/enumerate36b.cc", INDEPENDENT_BLOB)
    guard = "if(hi>36000000001ULL||lo>hi)"
    if second.count(guard) != 1:
        raise ValueError("Independent source guard changed")
    second = second.replace(guard, "if(hi>1000000000001ULL||lo>hi)")
    paths = []
    for name, code in (("wide", wide), ("independent", second)):
        cpp, exe = work / (name + ".cc"), work / name
        cpp.write_text(code)
        subprocess.run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        str(cpp), "-o", str(exe)], check=True)
        paths.append(exe)
    return paths

def archived_parts(archive, lo, hi):
    raw = archive.read_bytes()
    if hashlib.sha256(raw).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("Archive digest mismatch")
    parts, hits = [], []
    previous = -1
    for row in json.loads(raw)["inclusive_disjoint_windows"]:
        left, right = map(int, row["interval"])
        if not previous < left <= right:
            raise ValueError("Archived windows overlap or are unsorted")
        previous = right
        tuples = [tuple(map(int, x)) for x in row["hits"]]
        if any(not left <= x[0] <= right or witness(x[0]) != x for x in tuples):
            raise ValueError("Invalid archived witness")
        a, b = max(left, lo), min(right, hi)
        if a <= b:
            parts.append([a, b])
            hits.extend(x for x in tuples if a <= x[0] <= b)
    return parts, hits

def gaps(lo, hi, parts):
    result, cursor = [], lo
    for left, right in parts:
        if cursor < left:
            result.append([cursor, left - 1])
        cursor = right + 1
    if cursor <= hi:
        result.append([cursor, hi])
    return result

def run_binary(path, lo, end):
    proc = subprocess.run([str(path), str(lo), str(end)], check=True,
                          stdout=subprocess.PIPE, text=True)
    return [tuple(map(int, line.split())) for line in proc.stdout.splitlines()]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("lo", type=int)
    parser.add_argument("hi", type=int)
    parser.add_argument("archive", type=Path)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    lo, hi = args.lo, args.hi
    if not 150000000001 <= lo <= hi <= LAST_INDEX or hi-lo+1 >= 30000000000:
        parser.error("The shard must be inside the remaining 23-digit layer and smaller than 30 billion")
    if not LAST_INDEX*(LAST_INDEX+1)//2 < 10**23 <= (LAST_INDEX+1)*(LAST_INDEX+2)//2:
        raise ValueError("Incorrect last index")
    reused, found = archived_parts(args.archive, lo, hi)
    fresh = gaps(lo, hi, reused)
    reused_count = sum(b-a+1 for a,b in reused)
    fresh_count = sum(b-a+1 for a,b in fresh)
    if fresh_count + reused_count != hi-lo+1:
        raise ValueError("Gap accounting failed")
    with tempfile.TemporaryDirectory() as temp:
        wide, independent = build(Path(temp))
        control = scan([wide, independent], 20000, 300000)
        direct = [row for n in range(20000, 300001) if (row := witness(n)) is not None]
        if not control or control != direct:
            raise ValueError("Small direct control failed")
        high = scan([wide, independent], 333098297180, 333098297182)
        if high != [witness(333098297181)] or high[0] is None:
            raise ValueError("High-index positive control failed")
        for a,b in fresh:
            found += run_binary(wide, a, b)
        second = run_binary(independent, lo, hi+1)
    full = sorted(found)
    indices = [x[0] for x in full]
    if indices != sorted(set(indices)) or any(n < lo or n > hi for n in indices):
        raise ValueError("Duplicate or out-of-range full witness")
    if full != [witness(n) for n in indices] or [(x[0],x[2]) for x in full] != second:
        raise ValueError("Independent scan or arbitrary-precision witness mismatch")
    receipt = {"inclusive_indices":[lo,hi],"tested_indices":hi-lo+1,
               "wide_reused_indices":reused_count,"wide_fresh_indices":fresh_count,
               "wide_reused_intervals":reused,"wide_fresh_intervals":fresh,
               "independent_fresh_indices":hi-lo+1,
               "wide_archive_sha256":ARCHIVE_SHA256,
               "w109_source_git_blobs":[WIDE_BLOB,INDEPENDENT_BLOB],
               "controls":{"small":len(control),"high":high},
               "compiler":subprocess.check_output(["g++","--version"],text=True).splitlines()[0],
               "columns":["input_index","input_triangle","output_index","difference"],
               "independently_verified_hits":full}
    encoded=json.dumps(receipt,indent=2)+"\n"
    args.receipt.write_text(encoded)
    print(encoded,end="")

if __name__=="__main__":
    main()
