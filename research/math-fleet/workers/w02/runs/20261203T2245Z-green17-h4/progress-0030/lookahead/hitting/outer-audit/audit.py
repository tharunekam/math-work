"""Reconstruct every recorded exhaustive split of one outer H4 first-red case.

Uses no solver code. Claimed UNSAT subproblems are itemized as proof obligations.
The partition is independently justified by UCP in the stronger 23,355-clause CNF.
"""
from pathlib import Path
from hashlib import sha256
import collections, json, re, sys

HERE=Path(__file__).resolve().parent
HIT=HERE.parent
SOURCE=HIT/'continue-six'
FORMULA=HIT.parent/'multistage/checked-endpoint/all-symbolic.cnf'
FORMULA_HASH='36c9df77873b8d98fbce588ad0fcd3a121d3d84b4e4817229ba3cea62ba6ea31'
SOLVER_HASH='7359d6e2bc2bd34b225ae338d5abab83ea86b4a489cd0def2117704043f05486'

def mask(nums):
    ans=0
    for v in nums: ans|=1<<(abs(v)-1)
    return ans

def read_formula():
    assert sha256(FORMULA.read_bytes()).hexdigest()==FORMULA_HASH
    positive=[];negative=[]
    for line in FORMULA.read_text().splitlines()[1:]:
        row=list(map(int,line.split()));assert row.pop()==0
        if all(x>0 for x in row):positive.append(mask(row))
        else:assert all(x<0 for x in row);negative.append(mask(row))
    return positive,negative

def close(red,blue,pos,neg):
    while True:
        old=(red,blue)
        assert not red&blue
        for e in neg:
            if e&blue:continue
            r=e&~red;assert r
            if not r&(r-1):blue|=r
        for e in pos:
            if e&red:continue
            r=e&~blue;assert r
            if not r&(r-1):red|=r
        if (red,blue)==old:return old

def validate_split(cube,frames,pos,neg):
    prefix=tuple(cube)
    red=mask(v for v in cube if v>0);blue=mask(v for v in cube if v<0)
    before=[];after=[]
    for f in frames:
        red,blue=close(red,blue,pos,neg)
        edge=pos[f['edge']];assert not edge&red
        order=f['candidates'];chosen=f['chosen']
        assert all(v>0 for v in order) and len(order)==len(set(order))
        assert mask(order)==edge&~blue and 0<=chosen<len(order)
        children=[prefix+tuple(-v for v in order[:i])+(v,) for i,v in enumerate(order)]
        # First red in the recorded order exists in each satisfying extension of the prefix.
        # Distinct positions in this list force opposite colors for the earlier selected cell.
        before.extend(children[:chosen]);after.extend(children[chosen+1:])
        prefix=children[chosen];red|=mask([order[chosen]]);blue|=mask(order[:chosen])
    return before,after+[prefix]

def main():
    cell=int(sys.argv[1]) if len(sys.argv)>1 else 276
    key=tuple(map(int,(HIT/f'root-tail/cube-{cell}.txt').read_text().split()))
    assert key==tuple(-v for v in range(262,cell))+(cell,)
    s=json.loads((SOURCE/'state.json').read_text());pos,neg=read_formula()
    open_cubes={key};obligations=[];source={};counts=collections.Counter()
    def under(c):return tuple(c[:len(key)])==key
    for rec in s['iterations']:
        cube=tuple(rec['cube'])
        if not under(cube):continue
        assert cube in open_cubes and rec['formula_sha256']==FORMULA_HASH and rec['solver']['sha256']==SOLVER_HASH
        open_cubes.remove(cube);root=SOURCE/Path(rec['log']).parent
        assert tuple(map(int,(root/'assumptions.txt').read_text().split()))==cube
        out=(root/'run.log').read_bytes()
        result=out.splitlines()[-1];source[rec['log']]=sha256(out).hexdigest()
        stats=re.findall(rb'^seconds ([\d.e+-]+) nodes (\d+) splits (\d+) forced_red (\d+) motif_exclusions (\d+) empty_edges (\d+)',out,re.M)
        if stats:
            for k,v in zip(('nodes','splits','forced_red','motif_exclusions','empty_edges'),stats[-1][1:]):counts[k]+=int(v)
        else:assert rec['exit']==20 and out.strip()==b'UNSAT'
        if rec['exit']==20:
            assert result==b'UNSAT'
            counts['complete_runs']+=1;obligations.append({'cube':cube,'source_log':rec['log'],'evidence':'external-UNSAT-status'})
        else:
            assert rec['exit']==0 and result==b'UNKNOWN'
            file=root/'last-frontier.json';raw=file.read_bytes();g=json.loads(raw)
            source[str(file.relative_to(SOURCE))]=sha256(raw).hexdigest()
            assert tuple(g['assumptions'])==cube
            prior,later=validate_split(cube,g['frames'],pos,neg)
            assert list(map(list,prior))==rec['exhausted_siblings']
            counts['timeout_partitions']+=1;counts['independently_checked_split_frames']+=len(g['frames'])
            counts['prior_sibling_obligations']+=len(prior)
            obligations.extend({'cube':q,'source_log':rec['log'],'evidence':'external-prior-sibling-status'} for q in prior)
            assert not open_cubes.intersection(later) and len(set(later))==len(later)
            open_cubes.update(later)
    assert open_cubes==set(tuple(c) for c in s['pending'] if under(c))
    assert len(obligations)==len(set(tuple(r['cube']) for r in obligations))
    dest=HERE/f'tail-{cell}';dest.mkdir(exist_ok=True)
    for name,data in [('obligations',obligations),('pending',sorted(open_cubes)),('evidence-hashes',source)]:
        (dest/f'{name}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    report={'tail_first_red_DIMACS':cell,'outer_assumptions':key,'strengthened_formula_SHA256':FORMULA_HASH,
        'solver_SHA256':SOLVER_HASH,**counts,'open_cubes':len(open_cubes),'externally_exhausted':not open_cubes,
        'reported_leaf_regions_needing_refutation':len(obligations),'refutation_proofs_checked':0,
        'complete_H4_Lean_proof':False}
    (dest/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)
if __name__=='__main__':main()
