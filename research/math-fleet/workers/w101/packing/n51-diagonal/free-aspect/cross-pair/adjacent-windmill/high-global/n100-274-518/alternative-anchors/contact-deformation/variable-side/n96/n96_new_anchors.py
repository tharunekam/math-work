import collections,hashlib,json,os,subprocess
from pathlib import Path
import argparse
parser=argparse.ArgumentParser()
parser.add_argument('--inputs',type=Path,required=True)
parser.add_argument('--git',type=Path,required=True)
parser.add_argument('--extensions',type=Path,required=True)
parser.add_argument('--out',type=Path,required=True)
args=parser.parse_args()
inputs=json.loads(args.inputs.read_bytes())
anchors=inputs['anchors']
assert len(anchors)==3
source=inputs['original_rule_sources']
git=['git','-C',str(args.git),'cat-file','blob']
book={}
def add(k,mask,path,index):
    m=int(mask,16)
    assert m.bit_length()<k
    book.setdefault((k,m),(path,index))
for idx,(name,sha) in enumerate(source):
    data=subprocess.check_output(git+[sha],env={**os.environ,'GIT_NO_LAZY_FETCH':'1'})
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==sha
    d=json.loads(data)
    if 'newOblongs' in d:
        for j,r in enumerate(d['newOblongs']):add(*r['record'][:2],sha,j)
    else:
        for j,r in enumerate(d['rows']):add(*r[:2],sha,j)
        if 'newResta199Rule' in d:
            row=d['newResta199Rule'];add(row['parent'],row['mask'],sha,-1)
assert len(book)==130935
for name,expected in inputs['extensions'].items():
    f=args.extensions/name
    assert hashlib.sha256(f.read_bytes()).hexdigest()==expected
    for j,row in enumerate(json.loads(f.read_bytes())['rows']):add(*row[:2],f.name,j)
def indices(m):
    while m:
        b=m&-m;yield b.bit_length();m^=b
def area(m):
    return sum(k*(k+1) for k in indices(m))
order=sorted(book)
out=[];full=(1<<96)-1
for anchor in anchors:
    raw=full^int(anchor[0],16);assert area(raw)==504*504
    options={k:{1<<(k-1)} for k in indices(raw)}
    for parent,m in order:
        kids=list(indices(m))
        if any(k not in options for k in kids):continue
        curr={0}
        for k in sorted(kids,key=lambda i:len(options[i])):
            curr={a|b for a in curr for b in options[k] if not a&b}
            if not curr:break
        if curr:options.setdefault(parent,set()).update(curr)
    for k,v in options.items():assert all(not (m&~raw) and area(m)==k*(k+1) for m in v)
    rows=[[k,format(m,'x')] for k,v in sorted(options.items()) for m in sorted(v)]
    out.append({'first':anchor,'raw':format(raw,'x'),'options':rows})
    print('N96 source',anchor[0],'physical macro/leaf pairs',len(rows),flush=True)
args.out.write_text(json.dumps({'rule_count':len(book),'owners':out},separators=(',',':'))+'\n')
