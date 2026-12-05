"""Group adjacent certificate slices into small, scoped Lean declarations."""
from pathlib import Path
import re
import sys
import hashlib

def join(terms, op):
    if len(terms)==1:
        return terms[0]
    half=len(terms)//2
    return '('+op+' '+join(terms[:half],op)+' '+join(terms[half:],op)+')'

def group(source, names, chunk_size=16):
    helper,typ,op,part,until,tag=names
    start=source.index('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\ndef '+helper)
    end=source.index('theorem '+until+' ',start)
    section=source[start:end]
    helperline=next(s for s in section.splitlines() if s.startswith('def '+helper+' '))
    chunks=[(int(a),int(n)) for a,n in re.findall(r'^def '+part+r'\d+ := '+helper+r' (\d+) (\d+) \(by decide \+kernel\)$',section,re.M)]
    assert chunks and all(a+n==b for (a,n),(b,_) in zip(chunks,chunks[1:]))
    final=re.findall(r'^theorem (j\d+) : '+typ+r' (\d+) (\d+) :=',section,re.M)[-1]
    assert (int(final[1]),int(final[2]))==(chunks[0][0],sum(chunks[-1]))
    lines=[helperline]
    names=[]
    for index in range(0,len(chunks),chunk_size):
        runs=chunks[index:index+chunk_size]
        label=tag+str(index)
        terms=[f'({helper} {a} {n} (by decide +kernel)).down' for a,n in runs]
        lines.extend(['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',f'theorem {label} : {typ} {runs[0][0]} {sum(runs[-1])} :=\n  '+join(terms,op)])
        names.append(label)
    lines.append(f'theorem {final[0]} : {typ} {final[1]} {final[2]} := '+join(names,op))
    return source[:start]+'\n'.join(lines)+'\n'+source[end:]

if __name__=='__main__':
    source=Path(sys.argv[1]).read_text()
    for spec in [('checkNums','Slice','joinSlices','sc','unsat','numBlock'),('checkRows','SourceSlice','sourceJoin','ck','finiteOutcome','geomBlock')]:
        source=group(source,spec)
    data=source.encode()
    Path(sys.argv[2]).write_bytes(data)
    print(len(data),hashlib.sha256(data).hexdigest())
