"""Produce the 52 labelled one-Pasch trades of the four cyclic STS(13)."""
import argparse
import itertools
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from replay_witnesses import sections
from search_empty_block import block_rows, check_witness


def pasch_trades(section):
    trades = []
    for four in itertools.combinations(section, 4):
        support = set().union(*four)
        if len(support) != 6 or any(sum(x in t for t in four) != 2 for x in support):
            continue
        covered = {p for t in four for p in itertools.combinations(t, 2)}
        alternate = {t for t in itertools.combinations(sorted(support), 3)
                     if all(p in covered for p in itertools.combinations(t, 2))} - set(four)
        assert len(alternate) == 4
        trades.append((four, alternate))
    return trades


def all_traded_sections():
    found = set()
    for cyclic in sections():
        trades = pasch_trades(cyclic)
        assert len(trades) == 13
        for remove, add in trades:
            new = tuple(sorted(set(cyclic).difference(remove).union(add)))
            assert len({p for t in new for p in itertools.combinations(t,2)}) == 78
            found.add(new)
    all_sections = sorted(found)
    assert len(all_sections) == 52
    assert all(len(pasch_trades(s)) == 8 for s in all_sections)
    return all_sections


def run_chunk(binary, cases):
    lines = []
    for i, factors, holes, section in cases:
        row = [i,*holes]
        row += [x for f in factors for pair in f for x in pair]
        row += [x for triple in section for x in triple]
        lines.append(" ".join(map(str,row)))
    raw = subprocess.run([binary], input="\n".join(lines)+"\n",
                         text=True, capture_output=True, check=True).stdout.splitlines()
    assert len(raw) == len(cases)
    result = []
    for (i, factors, holes, section), line in zip(cases,raw):
        ident, ordin, exc, *hexes = line.split()
        assert int(ident) == i and len(hexes) == 5
        rows, special = block_rows(factors,holes)
        check_witness(rows, section, special, [int(x,16) for x in hexes])
        result.append([int(ordin),int(exc),hexes])
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue",type=Path)
    p.add_argument("binary",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--cyclic-calibration",type=Path,required=True)
    p.add_argument("--workers", type=int, default=1)
    args = p.parse_args()
    table = json.loads(args.catalogue.read_text())
    traded = all_traded_sections()
    cyclic = sections()
    configs, labels = [], []
    for entry in table:
        least = entry["starters"][0]
        for holes in [(0,13),*((0,k) for k in range(1,7))]:
            for section_id,s in enumerate(cyclic + traded):
                configs.append((len(configs),entry["factors"],holes,s))
                labels.append([least, list(holes),section_id])
    chunks = [configs[i:i+16] for i in range(0,len(configs),16)]
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        parts = pool.map(lambda chunk: run_chunk(args.binary.resolve(),chunk),chunks)
        outputs = list(itertools.chain.from_iterable(parts))
    calibration = {(a,tuple(h),s):(n,m) for a,h,s,n,m,_ in json.loads(args.cyclic_calibration.read_text())}
    assert len(calibration) == 392
    results = []
    for (label,h,s),(n,m,certificate) in zip(labels, outputs):
        if s < 4:
            assert calibration.pop((label,tuple(h),s)) == (n,m)
        else:
            results.append([label,h,s-4,n,m,certificate])
    assert not calibration and len(results) == 5096
    args.output.write_text(json.dumps(results,separators=(",",":"))+"\n")
    print("distinct traded sections",len(traded),"Pasch configurations per traded section",8)
    print("cyclic candidate-count calibration cases",392)
    print("noncyclic five-trace certificate records",len(results))
    print("ordinary candidates range",min(r[3] for r in results),max(r[3] for r in results))
    print("exceptional candidates range",min(r[4] for r in results),max(r[4] for r in results))


if __name__ == "__main__":
    main()
