"""Independently rebuild the exact diagonal occupancy table for every cutoff 67–101.

  c++ -O3 -march=native -std=c++20 wheel_subsets.cpp -o /tmp/wheel_subsets
  python3 -I verify_table.py /tmp/wheel_subsets diagonal-occupancy.csv
"""
import argparse
import csv
import subprocess
from collections import Counter
from math import comb, isqrt, prod
from pathlib import Path

FIRST, LAST = 67, 101

def primes_up_to(h):
    return [q for q in range(2, h + 1)
            if all(q % d for d in range(2, isqrt(q) + 1))]

def diagonal_histogram(h, pair_end, wheel, partial):
    primes = primes_up_to(h)
    # Each profile lies on one parity. Distinct offsets differ by a positive
    # even number below pair_end. No large prime can divide such a difference.
    independent = [q for q in primes if wheel % q and 2 * q >= pair_end]
    moments = [a * prod(q - k for q in independent) if a else 0
               for k, a in enumerate(partial)]
    while moments[-1] == 0:
        moments.pop()
    counts = [sum((-1)**(j-k) * comb(j, k) * moments[j]
                  for j in range(k, len(moments)))
              for k in range(len(moments))]
    assert min(counts) >= 0 and sum(counts) == moments[0] == prod(primes)
    assert moments[1] == h * prod(q - 1 for q in primes)
    assert all(m == sum(comb(j, k) * counts[j] for j in range(k, len(counts)))
               for k, m in enumerate(moments))
    return counts

def rebuild(executable, wheel):
    table = {}
    for end in range(FIRST, LAST + 1, 2):
        done = subprocess.run([executable, str(end), str(wheel)], check=True,
                              text=True, capture_output=True)
        lines = done.stdout.splitlines()
        assert len(lines) == 2
        for side, line in enumerate(lines):
            length, modulus, index, *partial = map(int, line.split())
            assert (length, modulus, index) == (end, wheel, side)
            h = end - 1 + side
            if h < FIRST:
                continue
            counts = diagonal_histogram(h, end, wheel, partial)
            table.update({(h,k):value for k,value in enumerate(counts) if value})
        print(f'Checked moments for cutoffs through {end}', flush=True)
    return table

def read_table(path):
    entries={}
    with path.open(newline='') as data:
        reader=csv.DictReader(data)
        assert reader.fieldnames == ['cutoff','units','starts']
        for row in reader:
            key=(int(row['cutoff']),int(row['units']))
            assert key not in entries and FIRST <= key[0] <= LAST
            entries[key]=int(row['starts'])
    return entries

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('executable')
    ap.add_argument('reference',type=Path)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--wheel',type=int,choices=(30,210),default=210)
    args=ap.parse_args()
    generated=rebuild(args.executable,args.wheel)
    if args.output is not None:
        with args.output.open('w',newline='') as data:
            writer=csv.writer(data,lineterminator='\n')
            writer.writerow(['cutoff','units','starts'])
            for (h,k),value in sorted(generated.items()):
                writer.writerow([h,k,value])
    expected=read_table(args.reference)
    if generated != expected:
        first=next(key for key in sorted(generated.keys()|expected.keys())
                   if generated.get(key)!=expected.get(key))
        raise SystemExit(f'First differing bin {first}: wheel {generated.get(first)}, reference {expected.get(first)}')
    lengths=Counter(h for h,k in generated)
    assert set(lengths)==set(range(FIRST,LAST+1))
    print(f'All {len(generated)} exact bins agree at all {len(lengths)} cutoffs {FIRST} through {LAST}.')

if __name__=='__main__':
    main()
