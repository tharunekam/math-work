"""Check a complete concrete LRAT table using arithmetic masks of falsified signed literals."""
from pathlib import Path
from hashlib import sha256
import argparse,json,resource,time
def literal_mask(row):
    out=0
    for lit in row:
        code=2*(abs(lit)-1)+int(lit>0)
        out|=1<<code
    return out
parser=argparse.ArgumentParser()
parser.add_argument('cnf',type=Path);parser.add_argument('lrat',type=Path);parser.add_argument('output',type=Path)
opts=parser.parse_args();start=time.monotonic()
with opts.cnf.open('rb') as f:
    words=f.readline().split();base=int(words[3]);table=[None]+[literal_mask(list(map(int,l.split()))[:-1]) for l in f]
assert len(table)==base+1
steps=hints=used=largest=0;empty=None
with opts.lrat.open('rb') as stream:
    for line in stream:
        data=list(map(int,line.split()));i=data[0];pivot=data.index(0,1);assert i>=len(table) and data[-1]==0 and empty is None
        target=literal_mask(data[1:pivot]);masked=target;contradiction=False
        for h in data[pivot+1:-1]:
            assert 0<h<len(table) and table[h] is not None
            hints+=1
            if contradiction:continue
            remaining=table[h]^(table[h]&masked);used+=1
            if not remaining:contradiction=True;continue
            assert remaining&(remaining-1)==0,(i,h)
            masked |= 1<<((remaining.bit_length()-1)^1)
        assert contradiction,i
        table.extend([None]*(i-len(table)));table.append(target)
        largest=max(largest,len(data)-pivot-2)
        steps+=1
        if not target:empty=i
assert empty
out={'steps':steps,'positive_hints':hints,'processed_hints':used,'max_hints_per_step':largest,'final_empty':empty,'wall_seconds':round(time.monotonic()-start,3),'peak_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
opts.output.write_text(json.dumps(out,indent=2)+'\n');print(out)
