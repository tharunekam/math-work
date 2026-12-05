"""Check the full rank census with independent Carlson intervals and exact integer certificates."""
import argparse
import gzip
import json
import math
from pathlib import Path
from zipfile import ZipFile

from flint import ctx
from check_archimedean_9932 import angles_and_period, verify_lattice
from census_height import verified_model
import pell_fibers
import w10_follow

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("basis_archive", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("projections", type=Path)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--end", type=int, default=381)
    parser.add_argument("--reproject", action="store_true")
    args = parser.parse_args()
    with ZipFile(args.basis_archive) as source:
        models = [verified_model(json.loads(line)) for line in source.open("basis-and-search.jsonl")]
    assert len(models) == len({tuple(row["abc"]) for row in models}) == 381
    models.sort(key=lambda row: (row["abc"] not in [[1,84,10333],[5,24,3749]],row["abc"]))
    w10_follow.records = pell_fibers.records
    for index in range(args.start, args.end):
        model = models[index]
        abc, rank = model["abc"], model["rank"]
        name = "-".join(map(str,abc)) + ".json.gz"
        ledger = json.loads(gzip.decompress((args.certificates/name).read_bytes()))
        scan = json.loads(gzip.decompress((args.projections/name).read_bytes()))
        assert ledger["abc"] == scan["abc"] == abc
        assert ledger["rank"] == rank
        first, second = ledger["runs"]
        power = 13*rank+3
        assert [first["heightDigits"],second["heightDigits"]] == [power+102,power+2]
        ctx.prec = (first["scaleDigits"]+100)*4
        angles, period = angles_and_period(abc, model["points"])
        assert period*10**8 > 1
        for run in (first,second):
            verify_lattice(run,angles)
        cutoff = lambda r: 2*(power+8+r["scaleDigits"]-r["heightDigits"])
        assert cutoff(first)<4000
        exponent = cutoff(second)
        assert scan["status"] == "completed"
        assert ledger["originalInputExponent"] == scan["boundExponent"] == exponent
        marks = scan["marks"]
        assert [u for u,v in marks] == sorted({u for u,v in marks})
        assert all(0 < u <= 10**exponent and v > 0 and
                   v*v == math.prod(1+a*u for a in abc) for u,v in marks)
        if args.reproject:
            replay = w10_follow.search(abc,10**exponent,10**8)
            assert replay["status"] == "completed"
            assert [list(pair) for pair in replay["marks"]] == marks
        if index%50 == 0 or len(marks) >=5:
            print(index,abc,rank,exponent,len(marks),flush=True)
    print(f"Verified rows {args.start} through {args.end-1}.",flush=True)

if __name__ == "__main__":
    main()
