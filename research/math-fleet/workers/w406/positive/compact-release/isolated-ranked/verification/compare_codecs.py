"""Compare all typed checkpoint boundaries of the two archived W406 state encodings."""
from pathlib import Path
import re,hashlib,json
root=Path(__file__).resolve().parent
def h(s):return hashlib.sha256(s.encode()).hexdigest()
def value(n):
    total=0
    for i in range(32):
        n,byte=divmod(n,256)
        total+=(byte&127)<<(7*i)
        if byte<128:return total,n
    raise ValueError('unterminated natural')
def record(p,code,xs):
    if p=='packed':
        l=code%64;c=(code>>6)%2;e=(code>>7)%256;size=(code>>15)%16
        optional=(code>>19)&1;code>>=20
        ids=[]
        for _ in range(size):
            ids.append(code%512);code>>=9
        if optional:prior,code=value(code)
        else:prior=0
        offset=code%65536;index=(code>>16)%524288;code>>=35
    else:
        fields=[]
        for _ in range(4):
            n,code=value(code);fields.append(n)
        l,c,e,size=fields;ids=[]
        for _ in range(size):
            n,code=value(code);ids.append(n)
        prior,code=value(code);offset,code=value(code);index,code=value(code)
    rest=[]
    for _ in range(4):
        n,code=value(code);rest.append(n)
    assert code==0
    nx,do,di,dn=rest
    finish=2**128
    factors=[xs[i] for i in ids]
    return [l,max(factors),c,2**e,factors,prior,[0,offset,index,index+nx-1 if nx else finish],
            [0,offset+do,index+di,index+di+dn-1 if dn else finish]]
def extract(filename,layout):
    s=(root/filename).read_text()
    xs=list(map(int,re.findall(r'private def factors : Array ℕ := #\[([\d,]+)\]',s)[-1].split(',')))
    declarations=re.findall(r'(?m)^(?:noncomputable )?def (a\d+) := ([CM]) (0x[\da-f]+) ([^\n]*)$',s)
    assert len(declarations)==2060
    rows=[]
    for i,(n,ctor,code,deps) in enumerate(declarations):
        assert n==f'a{i}'
        dep_groups=[list(map(int,re.findall(r'\ba(\d+)\b',ds))) for ds in re.findall(r'\[([^\]]*)\]',deps)]
        assert all(j<i for group in dep_groups for j in group)
        rows.append([n,ctor,record(layout,int(code,16),xs),dep_groups])
    packet=s.split('def packet : Packet :=',1)[1].split('end MathFleet.W114.Branch47Data',1)[0]
    hexbytes=re.findall(r'0x[\da-f]+',packet)
    assert hexbytes
    return rows,hexbytes
old,bytes_old=extract('PriorLifted.lean','packed')
new,bytes_new=extract('Isolated.lean','varint')
assert old==new and bytes_old==bytes_new
assert sum(len(t) for r in new for t in r[3])==2059
res={'rows':len(new),'edges':2059,'zero':sum(x[1]=='C' for x in new),'positive':sum(x[1]=='M' for x in new),
     'states_and_both_four_field_cursors_sha256':h(json.dumps(new,separators=(',',':'))),
     'payload_literal_count':len(bytes_old),'payload_literals_sha256':h('\n'.join(bytes_old)),
     'previous_cache_source':h((root/'PriorLifted.lean').read_text()),'current_isolated_source':h((root/'Isolated.lean').read_text()),
     'output_root':new[-1],'scope':'Both codecs produce identical full state, factor order, prior, every input and output cursor, and typed cut graph on all 2060 checkpoints. All explicit packet literal words match in order.'}
(root/'cross-codec.json').write_text(json.dumps(res,indent=2)+'\n')
print(res['states_and_both_four_field_cursors_sha256'],res['payload_literal_count'])

