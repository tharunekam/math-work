"""Exact high-edge matching test at infinity with zero or one frozen edge released."""
import argparse
import json
from collections import Counter
from itertools import product
from math import lcm
from pathlib import Path
from three_bridge import derive_slots, frozen_seed


def matches(outs, ins):
    def visit(index, occupied, current):
        if index == len(outs):
            yield tuple(current)
            return
        yield from visit(index + 1, occupied, current)
        a = outs[index]
        for b in ins:
            if a != b and b not in occupied:
                occupied.add(b); current.append((a, b))
                yield from visit(index + 1, occupied, current)
                current.pop(); occupied.remove(b)
    yield from visit(0, set(), [])


def screen(seed, dropped=None):
    outs, ins = derive_slots(seed)
    if dropped is not None:
        a, b = dropped
        if a >= 0: outs.append(a)
        if b >= 0: ins.append(b)
    outs.sort(); ins.sort()
    diffs = {abs(b-a) for a,b in product(outs,ins) if a!=b}
    scale=lcm(*diffs)
    # Normalizations are 2*scale, 4*scale, 8*scale for moments 0, 1, 2.
    if dropped is None:
        targets=(0,0,0)
    elif min(dropped)>=0:
        a,b=dropped; w=scale//(b-a); targets=(w,w*(a+b),w*(a+b)**2)
    else:
        a,b=dropped; u,sign=(a,1) if b<0 else (b,-1)
        targets=(0,sign*4*scale,sign*16*scale*u)
    info={(a,b):(scale//(b-a),(scale//(b-a))*(a+b),(scale//(b-a))*(a+b)**2)
          for a,b in product(outs,ins) if a!=b}
    count=Counter(); survivors=[]
    for hh in matches(outs,ins):
        count['matchings']+=1
        if dropped is not None and dropped in hh: continue
        if sum(info[e][0] for e in hh)!=targets[0]:continue
        count['first_moment']+=1
        # Under each admitted endpoint convention an equal number of high incoming/outgoing
        # slots is left unused. Every long edge has moment one equal to its orientation.
        if sum(info[e][1] for e in hh)+(len(outs)-len(ins))*4*scale!=targets[1]:continue
        count['first_two_moments']+=1
        rem_out=sorted(set(outs)-{a for a,b in hh}); rem_in=sorted(set(ins)-{b for a,b in hh})
        for source,sink in [(None,None)]+[(s,t) for s,t in product(rem_in,rem_out) if s!=t]:
            fw=[u for u in rem_out if u!=sink];rv=[u for u in rem_in if u!=source]
            if sum(info[e][2] for e in hh)+16*scale*(sum(fw)-sum(rv))!=targets[2]:continue
            count['first_three_moments_by_endpoints']+=1
            survivors.append({'release':dropped,'source':source,'sink':sink,'hh':hh,'forward':fw,'reverse':rv})
    return {'released_edge':dropped, 'scale':scale,'counts':dict(count),'survivors':survivors}


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--release-one',action='store_true');parser.add_argument('--output',type=Path);args=parser.parse_args()
    seed,blob=frozen_seed(); drops=[tuple(e) for e in seed['edges']] if args.release_one else [None]
    report={'source_blob':blob,'C':77,'seed':931,'scope':'No high endpoints or both unused, excluding self loops and restoration of a released high-high edge. Numerator moments at infinity normalize the coefficients of 1/n, 1/n², and 1/n³.','screens':[screen(seed,e) for e in drops]}
    print(json.dumps({ 'release_one':args.release_one,'screens':len(drops),'counts':dict(sum((Counter(row['counts']) for row in report['screens']),Counter())), 'survivors':sum(len(row['survivors'])for row in report['screens'])}))
    if args.output:args.output.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
