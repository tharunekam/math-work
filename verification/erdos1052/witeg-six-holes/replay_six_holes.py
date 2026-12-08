"""Replay witeg4's 922 H3 rows at Z=2^53 with six finite residue exclusions.

Usage: python replay_six_holes.py PATH_TO_erdos1052-cross-suppliers receipt.json --jobs 3
The six-term correction is used only for the two original residue-mode groups.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

PIN = '034fdec6eba2c93598a0d676314e1681242430b4'
SOURCE_SHA = '2110105f5bd663dea4e567cfc813dbc956aa6e840a3049e039239e72b6100fc3'
GROUPS = [
    ('even-base-exclusions.json', 849, False,
     '769cb23b1bb922a40cc0c83199a781b71c71459c89098b0797d40041fdb61a7d'),
    ('even-residue-exclusions.json', 31, True,
     'e19b24da8ef468333c72dbf18a4edc3c4db0c1529d37229b57af034ae0c2b207'),
    ('even-at-53.json', 42, True,
     'f8923bb1577b6cbb9384e8d33196fe730596a96ea8f03a213869d1522964536a'),
]

def initialize(source):
    global run
    old = '        tail-=F(4,3*Z)'
    assert sha256(source.encode()).hexdigest() == SOURCE_SHA and source.count(old) == 1
    correction = sum((Fraction(1,4)**j for j in range(6)),Fraction(0))
    assert correction == Fraction(1365,1024)
    new = f'        tail-=F({correction.numerator},{correction.denominator}*Z)'
    namespace = {'__name__': 'finite_tail_replay'}
    exec(compile(source.replace(old,new), 'even_abundance_six_holes.py','exec'),namespace)
    run = namespace['run']

def replay(case):
    w,group,residue = case
    result = run(w,2**53,limit=40000,lookahead=6,residue_bound=residue)
    assert not result['cutoff'] and not result['visit limit'],(w,result)
    return {'w':w,'group':group,'visited':result['visited'],'upper':result['upper'],'lower':result['lower']}

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('source_dir',type=Path)
    parser.add_argument('receipt',type=Path)
    parser.add_argument('--jobs',type=int,default=1)
    args=parser.parse_args()
    source=(args.source_dir/'even_abundance.py').read_text()
    cases=[]
    hashes={}
    for group,(filename,expected,residue,digest) in enumerate(GROUPS):
        data=(args.source_dir/filename).read_bytes()
        hashes[filename]=sha256(data).hexdigest()
        assert hashes[filename] == digest, filename
        entries=json.loads(data)
        assert len(entries)==expected
        cases.extend((w,group,residue) for w,_ in entries)
    assert len(cases)==len(set(w for w,_,_ in cases))==922
    with ProcessPoolExecutor(max_workers=args.jobs,initializer=initialize,initargs=(source,)) as pool:
        rows=list(pool.map(replay,cases,chunksize=2))
    rows.sort(key=lambda row:row['w'])
    totals=[]
    for group,(filename,_,residue,_) in enumerate(GROUPS):
        subset=[r for r in rows if r['group']==group]
        totals.append({'input':filename,'residue':residue,'rows':len(subset),
                       **{key:sum(row[key] for row in subset) for key in ('visited','upper','lower')}})
    result={'kind':'Independent exact-rational replay; no Lean verdict',
            'source':'witeg4/open-math-agents@'+PIN+'/research/erdos1052-cross-suppliers',
            'input_sha256':{'even_abundance.py':SOURCE_SHA,**hashes},
            'Z':2**53,'lookahead':6,'per_row_visit_limit':40000,
            'removed_exponents':[1,3,5,7,9,11], 'residue_correction':'1365/(1024*Z)',
            'groups':totals,'visited':sum(r['visited'] for r in rows),'rows':rows}
    args.receipt.write_text(json.dumps(result,separators=(',',':'),sort_keys=True)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='rows'},sort_keys=True),flush=True)

if __name__=='__main__':
    main()
