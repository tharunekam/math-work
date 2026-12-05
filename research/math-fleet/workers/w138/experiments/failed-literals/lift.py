"""Combine failed-literal refutations into one positive-hint RUP proof of the original geometry."""
import gzip
import hashlib
import json
import sys
from pathlib import Path
from discover import out,root,s,runner,getid
fixed=s.PINS
original=[tuple(row) for _,row in s.ROWS]
db=dict(enumerate(original,1))
nextid=len(original)+1
output=[]
accepted=[]
def candidates(line):
    nums=list(map(int,line.split()))
    z=nums.index(0,1)
    assert nums[-1]==0
    return nums[0], tuple(nums[1:z]),nums[z+1:-1]
def checked(claim,hints):
    false=set(claim)
    used=[]
    for h in hints:
        c=db[h]
        if any(-l in false for l in c):continue
        avail=[l for l in c if l not in false]
        if len(avail)>1:raise ValueError(('non-unit',h,avail,claim))
        used.append(h)
        if not avail:return used
        false.add(-avail[0])
    raise ValueError(('no conflict',claim))
def project(data,extra_input=None):
    global nextid
    ids={i:i for i in range(1,len(original)+1)}
    for i,(_,index) in enumerate(accepted,1+len(original)):
        ids[i]=index
    if extra_input is not None:ids[len(original)+len(accepted)+1]=None
    final=None
    for line in gzip.decompress(data).decode().splitlines():
        k,c,h=candidates(line)
        lifted=tuple(dict.fromkeys(c+(() if extra_input is None else (-extra_input,))))
        if any(-l in lifted for l in lifted):
            ids[k]=None
            continue
        refs=[ids[x] for x in h if ids[x] is not None]
        clean=checked(lifted,refs)
        db[nextid]=lifted
        ids[k]=nextid
        output.append(' '.join(map(str,(nextid,*lifted,0,*clean,0)))+'\n')
        if not c:final=nextid
        nextid+=1
    assert final is not None
    return final
def solve_under(extra,name,seed):
    folder=out/name;folder.mkdir(exist_ok=True)
    s.geometric_cnf.FIXED=fixed+tuple((*s.VARS[abs(l)-1][1:],l>0) for l in extra)
    s.VARS,s.ROWS=s.geometric_cnf.instance()
    assert [r for _,r in s.ROWS[len(original):]]==[(l,) for l in extra]
    s.OUT=folder
    inp=folder/'instance.cnf'
    s.dimacs(inp,list(range(1,len(s.VARS)+1)))
    cert=folder/f'seed-{seed}.lrat.gz'
    if not cert.is_file():s.solve(seed,runner,inp)
    return cert.read_bytes()
if __name__=='__main__':
    import os
    flags=sys.argv[1:] or ['79a0','9ab1']
    label='-'.join(flags)
    independent=os.environ.get('PROBE_MODE','')=='independent'
    for step,flag in enumerate(flags):
        lit=getid(flag)
        prior=[l for l,_ in accepted]
        orig=root/'w138-split'/flag/'seed-19.lrat.gz'
        if (not prior or independent) and orig.is_file():
            data=orig.read_bytes()
            if prior and independent:
                hold=accepted[:]
                accepted.clear()
                rid=project(data,lit)
                accepted[:]=hold
            else:rid=project(data,lit)
        else:
            data=solve_under(prior+[lit],f'{label}-premise{step}',19)
            rid=project(data,lit)
        accepted.append((-lit,rid))
        print('proved unit',-lit,'using',rid-len(original),'cumulative learned clauses',flush=True)
    data=solve_under([l for l,_ in accepted],label+'-last',int(os.environ.get('PROBE_SEED','19')))
    project(data)
    final=out/('combined-'+label);final.mkdir(exist_ok=True)
    full=final/'instance.cnf'
    s.geometric_cnf.FIXED=fixed
    s.VARS,s.ROWS=s.geometric_cnf.instance()
    s.dimacs(full,list(range(1,len(s.VARS)+1)))
    raw=final/'untrimmed.lrat';raw.write_text(''.join(output))
    trimmed=final/'proof.lrat'
    s.replay(full,raw,trimmed)
    data=trimmed.read_bytes()
    (final/'proof.lrat.gz').write_bytes(gzip.compress(data,compresslevel=6,mtime=0))
    rr=[candidates(t) for t in data.decode().splitlines()]
    result={'assumptions_discharged':flags,'derived_units':accepted,'original_cnf_sha256':hashlib.sha256(full.read_bytes()).hexdigest(),'proof_sha256':hashlib.sha256(data).hexdigest(),'steps':len(rr),'references':sum(len(h) for _,_,h in rr),'solver_seed':int(os.environ.get('PROBE_SEED','19')),'positive_rup_replayed':True}
    (final/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result,flush=True)
