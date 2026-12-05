"""Generate the 38 source modules for the sparse first half of a seven-red 102-cell interval."""
from pathlib import Path
from itertools import combinations
from functools import cache

WIDTH=102
arena=(1<<WIDTH)-1
left=(1<<51)-1
rows=[(a,d,sum(1<<(a+t*d) for t in range(17))) for d in range(1,7) for a in range(102-16*d)]
@cache
def forbidden(a,b):
    if a==b:return 0
    points=[2*a-b,2*b-a]
    if (a+b)%2==0:points.append((a+b)//2)
    return sum(1<<p for p in set(points) if 0<=p<102)
def ls(xs):
    return '['+','.join(map(str,xs))+']'
def geometries(rows):
    return '['+','.join(f'({a},{d})' for _,a,d in rows)+']'
def substates(s,reds,log,seq):
    rm=sum(1<<i for i in reds)
    bs=left & ~sum(1<<i for i in s)
    for a,b in combinations(reds,2):bs|=forbidden(a,b)
    allowed=arena & ~bs
    choices=[(mask&allowed,a,d) for a,d,mask in rows if not rm&mask]
    choices.sort(key=lambda p:p[0].bit_count())
    candidates,a,d=choices[0]
    cap=7-len(reds)
    if candidates==0:
        proof=f'split seeds {ls(reds)} {a} {d} [] (by decide) (by decide) (by decide +kernel) .nil'
        seq['empty']+=1
    else:
        gs=[]
        for base in range(min(30,len(choices))):
            gs=[];used=0
            for ch in choices[base:]+choices[:base]:
                if not (ch[0] & used):
                    gs.append(ch);used|=ch[0]
                    if len(gs)>cap:break
            if len(gs)>cap:break
        if len(gs)>cap:
            proof=f'pack seeds {ls(reds)} {geometries(gs)} (by decide) (by decide) (by decide) (by decide +kernel)'
            seq['pack']+=1
        else:
            js=[j for j in range(WIDTH) if candidates>>j&1]
            kids=[substates(s,[j]+reds,log,seq) for j in js]
            all='.nil'
            for e in reversed(kids):all=f'(.cons {e} {all})'
            proof=f'split seeds {ls(reds)} {a} {d} {ls(js)} (by decide) (by decide) (by decide +kernel) {all}'
            seq['split']+=1
    name='node'+str(len(log))
    log.append(f'private theorem {name} : Denied seeds {ls(reds)} :=\n  {proof}')
    return name
def admissible():
    return [[a,b,c] for a in range(17) for b in range(17,34) for c in range(34,51)
            if a+c!=2*b and all(mask&((1<<a)|(1<<b)|(1<<c)) for _,_,mask in rows if not (mask & ~left))]
if __name__=='__main__':
    tally={'pack':0,'split':0,'empty':0}
    triples=admissible()
    filenames=[]
    for k,ss in enumerate(triples):
        lines=[];entry=substates(ss,ss,lines,tally)
        name=f'HalfCase{k:02}'
        filenames.append(name)
        body=['import LowerPack','','namespace Green17Lower102.'+name,'set_option maxRecDepth 100000','set_option maxHeartbeats 0','',f'private def seeds : List Nat := {ls(ss)}','']+lines+['',f'theorem contradiction : Denied {ls(ss)} {ls(ss)} := {entry}','','end Green17Lower102.'+name,'']
        Path(name+'.lean').write_text('\n'.join(body))
    Path('halves-modules.txt').write_text('\n'.join(filenames)+'\n')
    print(len(triples),tally)
