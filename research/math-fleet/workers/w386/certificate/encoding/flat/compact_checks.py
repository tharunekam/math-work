from pathlib import Path
from hashlib import sha256
import re,json,sys
from compact_ground import joined
from render import HERE

def compact(work):
    m=json.loads((work/'manifest.json').read_text());n=m['base'];stop=m['last']+1
    orig=(work/'FlatAll.lean').read_text()
    # An explicit proof argument for each small decidable proposition frees the kernel after each check.
    helper='def segment (a : Nat)\n'
    terms=[]
    for k in range(8):
        start='a' if k==0 else f'(a+{k*16})'
        helper+=f'    (h{k} : ((List.range 16).all fun j => good ({start}+j)) = true := by decide +kernel)\n'
        terms.append(f'(cert {start} 16 h{k})')
    join=lambda ps:joined(ps).replace('joint','merge')
    helper+='    : PLift (Slice a (a+128)) := '+join(terms)+'\n'
    names=[];decl=[]
    for i in range(n,stop,128):
        if i+128<=stop:
            name='p'+str(i);names.append(name);decl.append(f'def {name} := segment {i}')
        else:
            for j in range(i,stop,16):
                name='p'+str(j);names.append(name);decl.append(f'def {name} := cert {j} {min(16,stop-j)}')
    start=orig.index('theorem checked');p=orig[start:]
    a=p.index(':=\n')+3;b=p.index('.down j lo');p=p[:a]+'  '+join(names)+p[b:]
    s='import FlatBase\nnamespace W386Flat\n'+helper+'\n'.join(decl)+'\n'+p
    return s
if __name__=='__main__':
    work=HERE/f'H3-c48-flat{int(sys.argv[1])}'
    s=compact(work);(work/'FlatCompact.lean').write_text(s);print(len(s.encode()))
