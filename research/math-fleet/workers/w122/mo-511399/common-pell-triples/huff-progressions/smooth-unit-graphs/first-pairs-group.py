#!/usr/bin/env python3
import collections
import itertools
import json
from pathlib import Path
import sys

def group_rows(prime_count,minimum):
    histogram=collections.Counter()
    retained=[]
    total=0
    source=Path(f"unit-pairs-sorted-{prime_count}.tsv")
    with source.open() as handle:
        rows=(tuple(map(int,line.split())) for line in handle)
        for (a,b),values in itertools.groupby(rows,lambda row:(row[0],row[1])):
            heights=sorted({row[2] for row in values})
            total+=len(heights)
            histogram[len(heights)]+=1
            if len(heights)>=minimum:
                retained.append([a,b,heights])
    Path(f"unit-pair-pools-{prime_count}.json").write_text(
        json.dumps(retained,separators=(",",":"))+"\n")
    profile={"primes":prime_count,"minimum":minimum,"pairs":sum(histogram.values()),
             "height_rows":total,"retained":len(retained),
             "histogram":dict(sorted(histogram.items()))}
    Path(f"unit-pair-profile-{prime_count}.json").write_text(
        json.dumps(profile,separators=(",",":"))+"\n")
    print(json.dumps({key:value for key,value in profile.items() if key!="histogram"}),flush=True)

if __name__=="__main__":
    group_rows(int(sys.argv[1]),int(sys.argv[2]))
