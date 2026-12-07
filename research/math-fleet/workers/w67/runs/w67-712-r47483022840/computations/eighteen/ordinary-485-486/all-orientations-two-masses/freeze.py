"""Select the requested two nonoverlapping model ranges and combine the receipts."""
from pathlib import Path
from hashlib import sha1,sha256
from collections import Counter
import json,sys
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d));from collect import collect

def blob(p):
    b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()

def take(src,dest,lo,hi):
    lines=[]
    for raw in src.read_bytes().splitlines(keepends=True):
        if not raw.endswith(b"\n"): continue
        line=raw.decode().rstrip("\n")
        rec=line.split()
        assert rec[0]in{'remaining','summary'} and len(rec) in {4,6}
        idx=int(rec[1])
        if lo<=idx<hi:lines.append(line)
    dest.write_text(''.join(s+'\n'for s in lines))
    seen=collect([dest])
    assert set(seen)==set(range(lo,hi)),sorted(set(range(lo,hi))-set(seen))
    return seen

if __name__=='__main__':
    left,right,supplement,roster=map(lambda s:Path(s).resolve(),sys.argv[1:5])
    bridge=Path(sys.argv[5]).resolve() if len(sys.argv)>5 else None
    output=d/'receipt.json'
    assert sha256(roster.read_bytes()).hexdigest()=='b7c3b749cfc9122f0dce5d07bb1e743afb64feb496b299a3ffeee21a0462d970'
    runs=[(left,0,379),(bridge,379,400),(right,400,823)] if bridge else [(left,0,400),(right,400,823)]
    covered={};logs=[];commands=[]
    for source,lo,hi in runs:
        label=d/f'baseline-{lo}-{hi-1}.log'
        now=take(source,label,lo,hi)
        assert set(covered).isdisjoint(now);covered.update(now);logs.append(label)
        if lo==0:commands.append('w67-dec6/ordinary486/all-two w67-dec6/ordinary486/485.words 823')
        else:
            label='all-cached-bridge.log' if lo==379 else 'all-cached-tail.log'
            commands.append(f'w67-dec6/ordinary486/all-two-cached w67-dec6/ordinary486/485.words {lo} {hi} 2 > w67-dec6/ordinary486/{label}')
    pairs={(idx,i,j)for idx,ids in covered.items() for i,j in ids}
    result=json.loads(supplement.read_text())
    assert result['exit_status']==0 and result['certified_pairs']==248 and result['roster_git_blob' if 'roster_git_blob' in result else 'catalogue_git_blob']==blob(roster)
    sup={tuple(map(int,s.split()[1:4])) for s in result['stdout'].splitlines()if s.startswith('closed ')}
    assert len(sup)==248 and pairs<=sup,sorted(pairs-sup)
    receipt=dict(ordinary_edges=485,colours=18,independent_masses=2,ordinary_models=len(covered),
        pairs_per_model=153,pairs_total=823*153,ordinary_model_ranges=[[lo,hi-1]for _,lo,hi in runs],
        baseline_commands=commands,
        baseline_sources={p.name:blob(p)for p in [d/'all_orientations_two.cpp',d/'all_orientations_cached.cpp']},
        baseline_split_logs={k.name:blob(k) for k in logs},baseline_pairs=sum(153-len(s)for s in covered.values()),
        supplemental_pairs=len(pairs),supplement_verified_pairs=len(sup),all_pairs_accounted_for=823*153,
        unresolved_pairs=0,supplement_git_blob=blob(supplement),ordinary_roster_git_blob=blob(roster))
    assert receipt['baseline_pairs']+receipt['supplemental_pairs']==receipt['all_pairs_accounted_for']
    output.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
