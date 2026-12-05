"""Emit two previously open original guards with their exact independent source trees."""
import gzip,json,hashlib,struct,sys
from pathlib import Path
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent))
from emit_hinted import leaf
sha=lambda x:hashlib.sha256(x).hexdigest()
sections=[];records=[]
for tag,index in [('fourteen',1),('fifteen',106)]:
    folder=D/tag
    a=json.loads((folder/(str(index)+'.json')).read_bytes());g=a['guard']
    m=json.loads((folder/'repair-summary.json').read_bytes());r=json.loads((D/(tag+'-repair-input.json')).read_bytes());assert g==m['guard']+r['examples'][index]
    raw=gzip.decompress((folder/(str(index)+'.ptree.gz')).read_bytes());assert sha(raw)==a['raw_sha256']
    ops=[v[0] for v in struct.iter_unpack('<H',raw)];at=len(ops);rows=0;leaves=0
    def unpack(path):
        global at,rows,leaves
        at-=1;v=ops[at]
        if not v:
            n,b=leaf(g,path);rows+=n;leaves+=1;return '(.leaf '+str(n)+' '+str(b)+')'
        blue=unpack(path+[-v]);red=unpack(path+[v]);return '(.split '+str(v-1)+' '+red+' '+blue+')'
    tree=unpack([]);assert at==0 and leaves==a['check']['unit_conflicts']
    lits='['+', '.join('('+str(abs(i)-1)+','+('true' if i>0 else 'false')+')' for i in g)+']'
    sections.append('def '+tag+'Guard : List Lit := '+lits+'\n\nprivate def '+tag+'Tree : Tree := '+tree+'\n\ntheorem '+tag+'NewRepair : Excluded '+tag+'Guard :=\n  exclude_tree _ '+tag+'Tree (by decide +kernel)\n\n#print axioms '+tag+'NewRepair\n')
    records.append(dict(case=tag,index=index,guard=g,removed_old_atom=m['drop'],unclosed_before_repair=True,raw_tree_sha256=sha(raw),source_rows=rows,source_unit_conflicts=leaves,positive_negative_forks=leaves-1))
ns='Green17FastPropagation.F6.Hinted.NewRepairs'
payload='import F6HintedRows\nnamespace '+ns+'\nopen Green17FastPropagation Green17FastPropagation.F6\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'+'\n'.join(sections)+'\nend '+ns+'\n'
f=D/'F6NewOriginalRepairs.lean';f.write_text(payload)
(D/'two-new-repair-origins.json').write_text(json.dumps(dict(sha256=sha(f.read_bytes()),bytes=f.stat().st_size,bindings=records),indent=2)+'\n')
print([(x['case'],len(x['guard']),x['source_rows'],x['source_unit_conflicts']) for x in records])

