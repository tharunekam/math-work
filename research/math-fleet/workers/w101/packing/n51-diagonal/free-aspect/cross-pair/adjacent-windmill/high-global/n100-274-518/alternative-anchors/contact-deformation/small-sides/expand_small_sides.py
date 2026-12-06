"""Replace every high tile of a real square with a disjoint, directly realized raw oblong."""
from collections import defaultdict
import argparse
import gzip
import hashlib
import json
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('ancestors',type=Path)
parser.add_argument('old',type=Path)
parser.add_argument('additional',type=Path,nargs='+')
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
def unpack(p):
    raw=p.read_bytes()
    return json.loads(gzip.decompress(raw) if p.name.endswith('.gz') else raw)
def bits(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()
        mask^=b
def dump(p,obj):
    p.write_bytes(gzip.compress((json.dumps(obj,separators=(',',':'))+'\n').encode(),compresslevel=6,mtime=0))
data=unpack(args.ancestors)
sources=[args.old]+args.additional
ruleIndex=defaultdict(dict)
for j,path in enumerate(sources):
    doc=unpack(path)
    for i,row in enumerate(doc if j==0 else doc['rows']):
        k,hx=row[:2];value=int(hx,16)
        assert value.bit_length()<=100 and value.bit_length()<k
        ruleIndex[k].setdefault(value,[j,i])
def step(root,side,known,positives):
    hist={'ancestors':len(root),'high':0,'hasAllRules':0,'partialAssignments':0,'realizations':0,'withNewRules':0,'newMasks':0}
    full=(1<<100)-1
    for i,(word,src,ordinal) in enumerate(root):
        ancestor=int(word,16);high=list(bits(ancestor>>100));raw=ancestor&full
        if not high:continue
        hist['high']+=1;high=[k+100 for k in high]
        if any(k not in ruleIndex for k in high):continue
        hist['hasAllRules']+=1
        # Every untouched source label below 101 stays in this physical replay.
        choices={k:[v for v in ruleIndex[k] if not v&raw] for k in high}
        if any(not x for x in choices.values()):continue
        trail=[]
        def visit(remaining,selected):
            hist['partialAssignments']+=1
            if not remaining:
                hist['realizations']+=1
                if any(ruleIndex[k][v][0] for k,v in trail):hist['withNewRules']+=1
                if selected not in known and selected not in positives:
                    assert sum(k*(k+1) for k in bits(selected))==side*side
                    positives[selected]=[word,src,ordinal,[[k,format(v,'x'),*ruleIndex[k][v]] for k,v in trail]]
                return
            viable=[]
            for k in remaining:
                ws=[v for v in choices[k] if not v&selected]
                if not ws:return
                viable.append((len(ws),k,ws))
            _,k,ws=min(viable)
            rest=[q for q in remaining if q!=k]
            for v in ws:
                trail.append((k,v));visit(rest,selected|v);trail.pop()
        visit(high,raw)
    hist['newMasks']=len(positives)
    return hist
overall={};ledgers={}
for s,a in data['ancestors'].items():
    known={int(x,16) for x,*_ in a if int(x,16).bit_length()<=100}
    pos={}
    overall[s]=step(a,int(s),known,pos)
    ledgers[s]=[[format(v,'x'),*trace] for v,trace in sorted(pos.items())]
    print(s,overall[s],flush=True)
pairs=[]
for a,b in data['pairs']:
    A={int(x,16) for x,*_ in data['ancestors'][str(a)] if int(x,16).bit_length()<=100}|{int(r[0],16) for r in ledgers[str(a)]}
    B={int(x,16) for x,*_ in data['ancestors'][str(b)] if int(x,16).bit_length()<=100}|{int(r[0],16) for r in ledgers[str(b)]}
    for m in A:
        other=((1<<100)-1)^m
        if other in B:pairs.append([a,b,format(m,'x'),format(other,'x')])
obj={'sourceSha256':hashlib.sha256(args.ancestors.read_bytes()).hexdigest(),
     'ruleFiles':[[f.name,hashlib.sha256(f.read_bytes()).hexdigest()] for f in sources],
     'rules':sum(map(len,ruleIndex.values())),'construction':'All original labels below 101 fixed; every original label above 100 replaced by one archived realized raw inventory. Pairwise disjointness required, all combinations searched.',
     'statistics':overall,'newAnchors':ledgers,'completeTwoBoardCovers':pairs}
dump(args.output,obj)
print('FINAL',json.dumps({'new':sum(len(r) for r in ledgers.values()),'covers':pairs}))
