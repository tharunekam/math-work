"""Extract complete zero subtrees from the original checked-cursor proof plan."""
import json, re, sys
from pathlib import Path
src=Path(sys.argv[1]).read_text()
factors=list(map(int, re.search(r'private def factors : Array ℕ := #\[([^\]]+)\]',src)[1].split(',')))
def spec(code):
    code=int(code,16)
    def read():
        nonlocal code
        shift=0; result=0
        for _ in range(32):
            byte=code%256; code//=256
            result+=(byte%128)<<shift
            if byte<128: return result
            shift+=7
        raise ValueError("unclosed encoded nat")
    level,threes,power,count=[read() for _ in range(4)]
    xs=[factors[read()] for _ in range(count)]
    prior,bit,offset,index,nx,db,do,di,dn=[read() for _ in range(9)]
    assert code==0
    def pos(b,o,i,n): return [b,o,i, i+n-1 if n else -1]
    return dict(level=level,b=max(xs),c=threes,D=str(1<<power),X=xs,prior=prior,
                before=pos(bit,offset,index,nx),after=pos(bit+db,offset+do,index+di,dn))
rows={}
for m in re.finditer(r'^private def a(\d+) := ([CM]) (0x[\da-f]+) ([^\n]+)$',src,re.M):
    i=int(m[1]); deps=[int(v) for v in re.findall(r'\ba(\d+)',m[4])]
    assert all(j<i for j in deps)
    rows[i]={'term':m[0],'spec':spec(m[3]),'kind':m[2],'deps':deps}
def closure(i):
    acc={i}; todo=[i]
    while todo:
        for j in rows[todo.pop()]['deps']:
            if j not in acc: acc.add(j);todo.append(j)
    return sorted(acc)
idx=2012
order=closure(idx)
mapping={old:new for new,old in enumerate(order)}
gs=[]
for old in order:
    v=rows[old];assert v['kind']=='C'
    t=v['spec'];xs=list(map(str,t['X']));z={**t,'X':xs,'deps':[mapping[j] for j in v['deps']]}
    gs.append(z)
r=gs[-1]
assert len(gs)==1599 and r['level']==41 and r['b']==383 and r['before']==[427409,26872,163417,163435] and r['after']==[727308,46178,278210,278210]
parts={'size':152084,'priced':114793,'edges':152083,'terminal':37291,'bound':128,
       'source_blob':'7c14a9f737c75763a522b7e8aab5193c46940dcc','groups':gs}
Path(sys.argv[2]).write_text(json.dumps(parts)+'\n')
print(len(gs),r)
