#!/usr/bin/env python3
"""Split the owner's exact row witnesses and recombine their half-open intervals."""
import hashlib
import json
from pathlib import Path
import sys
import re

if len(sys.argv) != 3:
    raise SystemExit("Usage: python3 split_authenticator.py ORIGINAL_LEAN OUTPUT_DIRECTORY")
src=Path(sys.argv[1]).resolve()
root=Path(sys.argv[2]).resolve()
root.mkdir(parents=True, exist_ok=True)
text=src.read_text()
assert hashlib.sha256(src.read_bytes()).hexdigest()=='4e420bba41ffc8ff898d75b7e65479129c5b3cb9f91940dacf7c370c9414a16d'
build=root/'split-sources'
build.mkdir(exist_ok=True)
start=text.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem fieldAt_0')
base=text[:start]
for line in ['private def Span ', 'private theorem span_batch ', 'private theorem span_join ', 'private def fieldAt ']:
    assert base.count(line)==1
    base=base.replace(line,line.removeprefix('private '))
# Keep the authored data, calculations and proofs in separately imported declarations.
# Each table is presented as an ordered list of small array literals. Lean's
# array append has exactly the element sequence of the original single literal.
def split_array(m):
    entries=[x.strip() for x in m[1].split(',') if x.strip()]
    assert all(re.fullmatch(r'(?:0x[0-9a-fA-F]+|[0-9]+)',v) for v in entries)
    groups=[entries[i:i+24] for i in range(0,len(entries),24)]
    assert [x for g in groups for x in g]==entries
    vs=[]
    for g in groups:
        name=f'component{len(constants)}'
        constants.append('private def '+name+' : Array Nat := #['+','.join(g)+']\n')
        vs.append(name)
    while len(vs)>1:
        vs=[f'(Array.append {vs[i]} {vs[i+1]})' if i+1<len(vs) else vs[i] for i in range(0,len(vs),2)]
    return vs[0] if vs else '#[]'
# Split before each of the large archived data declarations.
anchors=[base.index('def normalDictionary'),base.index('def maskDictionary'),base.index('def maskPool'),base.index('end Owner36PerfectInherited'),base.index('def actualMask'),base.index('theorem actualMask_specs')]
names=['Owner36AuditDictionary','Owner36AuditNormal','Owner36AuditMask','Owner36AuditPool','Owner36AuditRanks','Owner36AuditFunctions','Owner36AuditData']
starts=[0]+anchors
stops=anchors+[len(base)]
data_order=[]
for i,(n,a,b) in enumerate(zip(names,starts,stops)):
    raw=base[a:b]
    if i==0: result=raw+'end Owner36PerfectInherited\n'
    elif i<=3:
        constants=[]
        table=re.sub(r'#\[([^\]]*)\]',split_array,raw)
        ns=n.removeprefix('Owner36Audit')+'Words'
        module_names=[]
        for k in range(0,len(constants),2):
            module=n+'Literals'+str(k//2).zfill(2)
            declarations=''.join(constants[k:k+2]).replace('private def component','def component')
            (build/(module+'.lean')).write_text('import Init\nnamespace Owner36PerfectInherited.'+ns+'\n'+declarations+'end Owner36PerfectInherited.'+ns+'\n')
            module_names.append(module)
        data_order.extend(module_names)
        imports='import '+names[i-1]+'\n'+''.join('import '+m+'\n' for m in module_names)
        table=re.sub(r'\bcomponent([0-9]+)\b',lambda x: ns+'.component'+x[1],table)
        if i<=2:
            before, marker, after=table.partition('theorem ')
            assert marker
            definition=n+'Definition'
            (build/(definition+'.lean')).write_text(imports+'namespace Owner36PerfectInherited\n'+before+'end Owner36PerfectInherited\n')
            data_order.append(definition)
            result='import '+definition+'\nnamespace Owner36PerfectInherited\n'+marker+after+'end Owner36PerfectInherited\n'
        else:
            result=imports+'namespace Owner36PerfectInherited\n'+table+'end Owner36PerfectInherited\n'
    elif i==4:
        raw=raw.removeprefix('end Owner36PerfectInherited')
        result='import '+names[i-1]+raw+'end Owner36FullChecks\n'
    else:
        result='import '+names[i-1]+'\nnamespace Owner36FullChecks\nopen Owner36PerfectInherited Owner36Mask\n'+raw+'end Owner36FullChecks\n'
    (build/(n+'.lean')).write_text(result)
    data_order.append(n)
pattern=r"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem ((fieldAt|normalLawGood|rowGood)_(\d+)) : Span \2 \3 (\d+) :=\n  span_batch \2 \3 (\d+) \(by decide \+kernel\)\n"
pieces={}
for m in re.finditer(pattern,text):
    name,field,lo,hi,length=m.groups()
    assert int(hi)-int(lo)==int(length)
    pieces.setdefault(field,[]).append((name,int(lo),int(hi),m.group()))
def join(names):
    if len(names)==1:return names[0]
    mid=len(names)//2
    return '(span_join '+join(names[:mid])+' '+join(names[mid:])+')'
sections={}
allmodules=list(data_order)
for field,total,group in [('fieldAt',58,3),('normalLawGood',3214,10),('rowGood',3444,16)]:
    defns=pieces[field]
    assert defns[0][1]==0 and defns[-1][2]==total
    assert all(a[2]==b[1] for a,b in zip(defns,defns[1:]))
    sections[field]=[]
    for index in range(0,len(defns),group):
        part=defns[index:index+group]
        sym=field+'Block'+str(index//group)
        mod='Owner36Audit'+sym
        txt='import Owner36AuditData\nnamespace Owner36FullChecks\nopen Owner36PerfectInherited Owner36Mask\n'
        txt+=''.join(x[3] for x in part)
        txt+=f'theorem {sym} : Span {field} {part[0][1]} {part[-1][2]} :=\n  '+join([x[0] for x in part])+'\nend Owner36FullChecks\n'
        (build/(mod+'.lean')).write_text(txt)
        allmodules.append(mod)
        sections[field].append(sym)
final=''.join('import '+m+'\n' for m in allmodules[len(data_order):])+'namespace Owner36FullChecks\nopen Owner36PerfectInherited Owner36Mask\n'
for field,total in [('fieldAt',58),('normalLawGood',3214),('rowGood',3444)]:
    final+=f'private theorem {field}All : Span {field} 0 {total} :=\n  '+join(sections[field])+'\n'
final+=text[text.index('theorem allAuthentic : Authentic packedOracle'):]
final+='\n#print axioms Owner36FullChecks.allAuthentic\n'
(build/'Owner36AuditComplete.lean').write_text(final)
allmodules.append('Owner36AuditComplete')
(root/'split-plan.json').write_text(json.dumps({'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'source_witnesses':{f:len(ds) for f,ds in pieces.items()},'module_order':allmodules,'generated_sha256':{m:hashlib.sha256((build/(m+'.lean')).read_bytes()).hexdigest() for m in allmodules}},indent=2)+'\n')
print(len(allmodules),{f:len(ds) for f,ds in pieces.items()})
