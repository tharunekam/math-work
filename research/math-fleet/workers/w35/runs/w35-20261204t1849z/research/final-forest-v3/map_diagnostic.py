"""Map official checker line numbers back to the frozen component bytes without modifying them."""
from pathlib import Path
from hashlib import sha256
import json, difflib, sys
V=Path(__file__).resolve().parent;W=V.parent
m=json.loads((V/'assembly.json').read_text());source=(V/m['submission_path']).read_bytes()
assert sha256(source).hexdigest()==m['sha256']
cursor=source.index(b'\n\n')+2
rows=[]
for i,item in enumerate(m['inputs']):
    raw=(W/item['path']).read_bytes();assert sha256(raw).hexdigest()==item['sha256']
    n=item['body_bytes'];part=source[cursor:cursor+n];assert sha256(part).hexdigest()==item['body_sha256']
    first=source[:cursor].count(b'\n')+1;last=first+part.count(b'\n')-1
    r={'role':item['role'],'path':item['path'],'assembled_lines':[first,last],'raw_sha256':item['sha256'],'body_sha256':item['body_sha256']}
    a=raw.decode().splitlines();b=part.decode().splitlines()
    matcher=difflib.SequenceMatcher(a=a,b=b,autojunk=False)
    r['identical_line_ranges']=[[first+k.b,first+k.b+k.size-1,k.a+1] for k in matcher.get_matching_blocks() if k.size]
    rows.append(r);cursor+=n
    if i+1<len(m['inputs']): assert source[cursor:cursor+1]==b'\n';cursor+=1
assert cursor==len(source)
if len(sys.argv)>1:
    for q in map(int,sys.argv[1:]):
        row=next((r for r in rows if r['assembled_lines'][0]<=q<=r['assembled_lines'][1]),None)
        if row:
            orig=next((o+q-p for p,e,o in row['identical_line_ranges'] if p<=q<=e),None)
            print(f'{q}: '+row['path']+':'+(str(orig) if orig else '(assembly-only line)'))
        else: print(f'{q}: (canonical import, section separator, or checker-appended/prepended audit)')
else:
    out={'sha256':m['sha256'],'source_lines':source.count(b'\n'),'scope':'coordinates before the official checker injects audit commands; use canonical normalized diagnostic line','roles':rows}
    print(json.dumps(out,indent=2))
