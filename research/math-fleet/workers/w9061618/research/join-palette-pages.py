"""Join verified consecutive palette pages into one Lean coverage theorem."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

parser=ArgumentParser(description=__doc__)
parser.add_argument('lean',type=Path)
parser.add_argument('pages',type=Path)
parser.add_argument('dependencies',type=Path)
parser.add_argument('module')
args=parser.parse_args()
assert args.module.isidentifier() and args.module.isascii()
stage=args.pages.resolve()
kernel=args.lean.resolve()
leanpath='.'+os.pathsep+str(args.dependencies.resolve())
pages=json.loads((stage/'palette-pages.json').read_bytes())
audit=json.loads((stage/'palette-receipt.json').read_bytes())
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in audit['compiler']
assert len(audit['pages'])==len(pages) and pages
items=[]
for i,(page,receipt) in enumerate(zip(pages,audit['pages'])):
    name=page['module']
    assert page['source_sha256']==sha256((stage/(name+'.lean')).read_bytes()).hexdigest()
    assert all(receipt[k]==v for k,v in page.items()) and receipt['exit']==0
    if i:assert pages[i-1]['first']+pages[i-1]['records']==page['first']
    items.append((name,'('+name+'.page.map Prod.fst)','(page_models _ '+name+'.covers)'))
def combine(entries):
    if len(entries)==1:return entries[0][1:]
    mid=len(entries)//2
    a,ha=combine(entries[:mid]);b,hb=combine(entries[mid:])
    return '('+a+' ++ '+b+')','(E19PaletteJoin.append '+ha+' '+hb+')'
level=0
created=[]
while True:
    layer=[]
    for n in range(0,len(items),16):
        children=items[n:n+16]
        name=args.module if len(items)<=16 else args.module+'L'+str(level)+'B'+str(n//16)
        catalog,proof=combine(children)
        text='\n'.join(['import E19PaletteJoin',*('import '+row[0] for row in children),
                       '',f'namespace {name}','open E19PaletteJoin',
                       'def models : List (List Nat) := '+catalog,
                       'theorem covers : CoveredList models := '+proof,
                       '#print axioms covers',f'end {name}',''])
        (stage/(name+'.lean')).write_text(text)
        cmd=[str(kernel),'-j1','-DElab.async=false','-DwarningAsError=true','--json',
             '-o',name+'.olean',name+'.lean']
        (stage/(name+'.command')).write_text('LEAN_PATH='+shlex.quote(leanpath)+' '+shlex.join(cmd)+'\n')
        done=subprocess.run(cmd,cwd=stage,env={**os.environ,'LEAN_PATH':leanpath},capture_output=True)
        (stage/(name+'.exit')).write_text(str(done.returncode)+'\n')
        (stage/(name+'.stdout')).write_bytes(done.stdout);(stage/(name+'.stderr')).write_bytes(done.stderr)
        assert done.returncode==0 and not done.stderr,(name,done.stdout[:600])
        msgs=[json.loads(l) for l in done.stdout.splitlines()]
        assert len(msgs)==1 and msgs[0]['severity']=='information'
        term=msgs[0]['data']
        m=re.fullmatch("'"+re.escape(name)+r"\.covers' depends on axioms: \[([^\]]+)\]",term)
        assert m and set(m.group(1).split(', '))<={'Classical.choice','propext','Quot.sound'}
        created.append({'module':name,'source_sha256':sha256(text.encode()).hexdigest(),'axioms':term})
        layer.append((name,name+'.models',name+'.covers'))
    if len(layer)==1:break
    items=layer;level+=1
(stage/'palette-join.json').write_text(json.dumps({'first':pages[0]['first'],
    'records':sum(p['records'] for p in pages),'modules':created},indent=2)+'\n')
print(args.module, 'verified',sum(p['records'] for p in pages),'consecutive models')
