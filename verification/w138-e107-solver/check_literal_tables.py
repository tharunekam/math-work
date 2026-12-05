"""Independently decode the actual Lean numeral tables and compare every row to the retained LRAT."""
import gzip,hashlib,json,re,sys,tempfile
from pathlib import Path
from group_bench import solve, trim_lrat

def pages(src,name):
    found=re.findall(r'^def '+name+r'(\d+) : Array Nat := #\[(.*?)\]$',src,re.M)
    assert [int(i) for i,_ in found]==list(range(len(found)))
    return [int(v,0) for _,row in found for v in row.split(',') if v]

def uniform(x,w):
    parts=[]
    while x>1:
        parts.append(x%2**w);x>>=w
    assert x==1
    return parts

def rice(x):
    w=x%16;x//=16;parts=[]
    while x>1:
        zero=(x&-x).bit_length()-1;x>>=zero+1
        parts.append((zero<<w)+x%2**w);x>>=w
    assert x==1
    return parts

def sorted_row(encoded):
    current=-1;vs=[]
    for delta in rice(encoded):
        current+=1+delta;vs.append(current)
    return vs

def check(source,trace):
    raw=gzip.decompress(trace.read_bytes())
    with tempfile.NamedTemporaryFile() as f:
        f.write(raw);f.flush();variables,allrows,base,steps=trim_lrat(f.name)
    ids=base+[j for j,_,_ in steps];ren={j:i for i,j in enumerate(ids)}
    orig=[allrows[j-1][1] for j in base]+[c for _,c,_ in steps]
    var=sorted({abs(l) for c in orig for l in c});dense={v:i for i,v in enumerate(var)}
    rows=[[2*dense[abs(v)]+int(v>0) for v in c] for c in orig]
    hints=[[ren[h] for h in hs] for _,_,hs in steps]
    s=source.read_text()
    geom_words=pages(s,'lA');diff_words=pages(s,'lD');learn_words=pages(s,'learn');pool_words=pages(s,'poolCode')
    assert len(geom_words)==(len(base)+3)//4 and len(diff_words)==len(base)-len(geom_words)
    from_words=[]
    for i in range(len(base)):
        if i%4==0:decoded=uniform(geom_words[i//4],11)
        else:
            decoded=[];delta=rice(diff_words[i//4*3+i%4-1])
            prev=from_words[-1]
            for j,z in enumerate(delta):
                old=(prev[j] if j<len(prev) else 0)
                decoded.append(old+(z//2 if z%2==0 else -(z//2+1)))
        assert decoded==rows[i],('original input',i)
        from_words.append(decoded)
    assert len(learn_words)==len(steps)
    for i,w in enumerate(learn_words):
        assert sorted_row(w)==sorted(rows[len(base)+i]),('learned row',i)
    assert len(pool_words)==(len(steps)+127)//128
    checked_pairs=0
    for i,w in enumerate(pool_words):
        actual=sorted_row(w);expect=sorted({j for h in hints[128*i:128*(i+1)] for j in h})
        assert actual==expect,('antecedent pool',i)
        checked_pairs+=len(actual)
    phys=re.search(r'(?m)^def physical : Array Nat := #\[(.*)\]$',s)
    actual_physical=[int(t,0) for t in phys[1].split(',')]
    expected=[256*a+16*b+c+(4096 if kind=='auxiliary' else 0) for j in var for kind,a,b,c in [variables[j-1]]]
    assert actual_physical==expected
    exact_units='['+','.join(f'(({a},{b},{c}),{str(bit).lower()})' for a,b,c,bit in solve.PINS)+']'
    assert re.search(r'(?m)^def units : List W40Rules.Unit := (.*)$',s)[1]==exact_units
    return {'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'source_bytes':source.stat().st_size,
      'lrat_sha256':hashlib.sha256(raw).hexdigest(),'physical_variables':len(var),'original_CNF_rows':len(allrows),
      'geometric_rows':len(base),'learned_rows':len(steps),'comparison':'every input in order, every sorted learned literal, every candidate pool and every physical-code/target-unit entry',
      'pools':len(pool_words),'pool_entries':checked_pairs,'retained_positive_hints':sum(map(len,hints)),'outcome':'PASS'}
if __name__=='__main__':print(json.dumps(check(*map(Path,sys.argv[1:3])),indent=2),flush=True)
