"""Decode the standalone source, replay its ordered binary resolutions, and check LRAT."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import gzip, json, re, subprocess, sys, tempfile
from collections import Counter
from inputs import original,array,chunks
from numeric_resolution import encode,resolve,TAUT
from verify_geometric_base import rule_rows

def ordered(source,learned):
    first=array(source,'reasonA');second=array(source,'reasonB')
    words=chunks(source,'reason',learned,64)
    fuel=int(re.search(r'def reasonList .*? (\d+) \(reasonRead i\)',source)[1])
    width=int(re.search(r'\(p >>> \((\d+) \*',source[source.index('def reasonDecode'):])[1])
    vals=[]
    for k,w in enumerate(words):
        row=[]
        for _ in range(fuel):
            if w<=1: break
            if w%2==0:
                rank=(w>>1)%128;value=(first[k//256]>>(width*rank))%(1<<width);w>>=8
            elif w%4==1:
                rank=(w>>2)%256;value=(second[k//256]>>(width*rank))%(1<<width);w>>=10
            else:value=(w>>2)%(1<<width);w>>=width+2
            row.append(value)
        if w!=1:raise ValueError('Invalid ordered parent terminator')
        vals.append(row)
    return vals

def verify(sfile,cnf,trace,checker):
    source=sfile.read_text()
    ids,cs,ls,b=original(cnf,trace)
    ix={v:i for i,v in enumerate(ids)}
    selected=rule_rows(source,b,cnf)
    if selected!=ls[:b]: raise ValueError('Rule table does not match DIMACS inputs')
    db=list(map(encode,selected))
    parents=ordered(source,len(ls)-b)
    raw=sha256();refs=hits=0;repetitions=Counter()
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        proof=Path(tmp)/'decoded.lrat'
        with gzip.open(trace,'rt') as inp,proof.open('wb') as out:
            for j,(row,line) in enumerate(zip(parents,inp,strict=True)):
                v=list(map(int,line.split()));z=v.index(0,1)
                if [ix[x] for x in v[z+1:-1]]!=row:raise ValueError(f'Incorrect ordered row {j}')
                if any(i>=len(db) for i in row):raise ValueError('Forward reference')
                refs+=len(row);repetitions.update(row)
                cs_rev=list(reversed(row))
                result=db[cs_rev[0]] if cs_rev else TAUT
                for i in cs_rev[1:]:
                    result=resolve(result,db[i]);hits+=1
                if result!=encode(ls[b+j]):raise ValueError(f'Incorrect exact resolution at row {j}')
                db.append(result)
                blob=(' '.join(map(str,[ids[b+j],*cs[b+j],0,*(ids[i] for i in row),0]))+'\n').encode()
                out.write(blob);raw.update(blob)
        if db[-1]!=(0,0):raise ValueError('Final clause is nonempty')
        c=subprocess.run([str(checker.resolve()),str(cnf.resolve()),str(proof)],text=True,capture_output=True)
        if c.returncode or 'VERIFIED' not in c.stdout:raise ValueError(c.stdout+c.stderr)
    return dict(source_sha256=sha256(sfile.read_bytes()).hexdigest(),source_bytes=sfile.stat().st_size,
      input_cnf_sha256=sha256(cnf.read_bytes()).hexdigest(),input_lrat_sha256=sha256(gzip.decompress(trace.read_bytes())).hexdigest(),
      geometric_universe=35751,selected_geometric_inputs=b,learned=len(parents),audited_dense_rows=len(db),
      exact_ordered_hints=refs,explicit_binary_resolutions=hits,propagation_scans=0,final_empty=True,
      raw_cached_clause_magnitude_bytes=sum((x.bit_length()+7)//8 for pair in db for x in pair),
      largest_cached_coordinate_bits=max(v.bit_length() for p in db for v in p),
      largest_decoded_row=max(map(len,parents)),recovered_lrat_sha256=raw.hexdigest(),
      checker_sha256=sha256(checker.read_bytes()).hexdigest(),checker_stdout=c.stdout,checker_exit=c.returncode)
if __name__=='__main__':
    p=ArgumentParser()
    for k in ['source','cnf','trace','checker']:p.add_argument(k,type=Path)
    a=p.parse_args();print(json.dumps(verify(a.source,a.cnf,a.trace,a.checker),indent=2))
