"""Split a generated ordinary RUP proof without changing its input or inference terms."""
import argparse,hashlib,json
from pathlib import Path

def split(source,out,prefix,limit):
    text=source.read_text();body,tail=text.rsplit('theorem unsat ',1)
    parts=body.split('-- Original trimmed LRAT clause ')
    assert len(parts)>1
    start=parts[0].replace('private theorem forced','theorem forced')
    ns=next(x.removeprefix('namespace ') for x in start.splitlines() if x.startswith('namespace '))
    out.mkdir(parents=True,exist_ok=True);order=[prefix+'Input']
    (out/(order[0]+'.lean')).write_text(start+'end '+ns+'\n')
    groups=[];group=[];chars=0
    for part in parts[1:]:
        chunk='-- Original trimmed LRAT clause '+part.replace('private theorem learned','theorem learned',1)
        if group and chars+len(chunk)>limit:groups.append(group);group=[];chars=0
        group.append(chunk);chars+=len(chunk)
    if group:groups.append(group)
    for i,g in enumerate(groups):
        name=prefix+'Proof'+str(i)
        source='\n'.join(['module','public import '+order[-1],'public section','namespace '+ns,
            'set_option maxRecDepth 100000','set_option maxHeartbeats 0',''])
        for ch in g:source+=ch
        if i+1==len(groups):source+='theorem unsat '+tail
        else:source+='end '+ns+'\n'
        (out/(name+'.lean')).write_text(source);order.append(name)
    out.joinpath(prefix+'-sources.json').write_text(json.dumps({'order':order,'sha256':{
        n:hashlib.sha256(out.joinpath(n+'.lean').read_bytes()).hexdigest() for n in order}},indent=2)+'\n')
    return order
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--prefix',default='SparseOrdinaryRUP');p.add_argument('--limit',type=int,default=55000)
    a=p.parse_args();print(*split(a.source,a.out,a.prefix,a.limit),sep='\n')
