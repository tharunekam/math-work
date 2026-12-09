"""Generate finite integer certificates for the two ordered rational grids."""
from bisect import bisect_left,bisect_right
from math import isqrt
from pathlib import Path
import hashlib,json,sys
out=Path(__file__).parent
if len(sys.argv)!=2:
    raise SystemExit('usage: python generate.py DIRECTORY_CONTAINING_generate_grid.py')
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from generate_grid import dictionary

def powers():
    v=[(1,0)]
    for k in range(38):
        a,b=v[0];v.insert(0,(b-a,a))
    for k in range(260):
        a,b=v[-1];v.append((b,b+a))
    return [(0,0)]+v

def pair_values(phase,vals):
    pool=powers();positions={v:i for i,v in enumerate(vals)};unit=1<<308;den=2*unit;num=unit+isqrt(5*unit**2)
    label=[];meta=[];cuts=[]
    for i,(a,b) in enumerate(pool):
        for j,(c,d) in enumerate(pool):
            good=not j or (j+phase+3)%2==0
            y=(10000*(den*(2*b-a+c)+num*(2*a+b+d)))//den
            label.append(positions[y] if good else 0)
    maxpairs=0
    for i,y in enumerate(vals):
        l=bisect_left(vals,y+299992);r=bisect_right(vals,y+486008)
        meta.append(l+(r<<16)+(len(cuts)<<32));maxpairs=max(maxpairs,r-l)
        for z in vals[l:r]:
            for j in (1,2,3):
                q=y+j*(z-y)//6
                k=bisect_left(vals,max(q-8,0))
                if k==len(vals) or vals[k]>q+8:
                    cuts.append(4*k+j);break
            else:raise ValueError((phase,y,z))
    return {'Value':vals,'Rank':label,'Meta':meta,'Witness':cuts},maxpairs

def balanced(labels):
    if len(labels)==1:return labels[0]
    k=len(labels)//2
    return '(join '+balanced(labels[:k])+' '+balanced(labels[k:])+')'

def generate(ph):
    vals=dictionary(ph);fields,maxpairs=pair_values(ph,vals);ns='A154258.RankedGrid.P'+str(ph)
    prefix='RankP'+str(ph);imports=['RankedSpan'];decl=[];fieldrefs={};outputs={}
    for tag,values in fields.items():
        bits=max(x.bit_length() for x in values)
        per={'Value':8,'Rank':32,'Meta':16,'Witness':32}[tag]
        words=[sum(x<<(bits*i) for i,x in enumerate(values[n:n+per])) for n in range(0,len(values),per)]
        refs=[]
        for start in range(0,len(words),32):
            name=tag.lower()+'Page'+str(start//32)
            data=', '.join(hex(x) for x in words[start:start+32])
            decl.append(f'def {name} : Array Nat := #[{data}]');refs.append(name)
        fieldrefs[tag]=(bits,per,refs);decl.append(f'def {tag.lower()}Pages : Array (Array Nat) := #['+', '.join(refs)+']')
    def write(name,imports,forms):
        txt=''.join('import '+x+'\n' for x in imports)+'set_option maxHeartbeats 0\nset_option maxRecDepth 200000\nset_option Elab.async false\nnamespace '+ns+'\n'+'\n'.join(forms)+'\nend '+ns+'\n'
        (out/(name+'.lean')).write_text(txt);return name
    last='RankedSpan'; pages=[]
    for start in range(0,len(decl),12):
        last=write(prefix+f'Page{start//12:02}',[last],decl[start:start+12]);pages.append(last)
    def at(tag,var):
        bits,per,_=fieldrefs[tag];return f'packed {tag.lower()}Pages {bits} {per} ({var})'
    forms=[f'def size : Nat := {len(vals)}',f'def idxMeta (i : Nat) : Nat := {at("Meta","i")}',f'def index (i : Nat) : Nat := {at("Value","i")}',f'def ranks (i j : Nat) : Nat := {at("Rank","i*300+j")}',
           'def leftEdge (i : Nat) : Nat := idxMeta i % 65536','def rightEdge (i : Nat) : Nat := (idxMeta i >>> 16) % 65536',
           f'def obstruction (i d : Nat) : Nat := {at("Witness","(idxMeta i >>> 32)+d")}',
           'def tables : Tables := ⟨size,index,ranks,leftEdge,rightEdge,fun i d => obstruction i d % 4,fun i d => obstruction i d / 4⟩']
    data=write(prefix+'Data',[last],forms);meta={'pages':pages,'data':data,'size':len(vals),'pairs':len(fields['Witness']),'max_pairs_per_row':maxpairs}
    probes=[f'theorem edge_{k} : span (cells tables) {k} 16=true := by decide +kernel' for k in (0,len(vals)//2,len(vals)-16)]
    probes += [f'theorem label_{k} : span (labels tables {ph}) {k} 150=true := by decide +kernel' for k in (0,45000,89850)]
    for k in (0,len(vals)//2,len(vals)-16):probes.append(f'#print axioms edge_{k}')
    for k in (0,45000,89850):probes.append(f'#print axioms label_{k}')
    probe=write(prefix+'Probe',[data],probes);meta['probe']=probe
    groups={}
    for tag,N,f in [('Cells',len(vals),'cells tables'),('Labels',90000,f'labels tables {ph}')]:
        groups[tag]=[];block=512;chunk=32
        for b in range(0,N,block):
            stop=min(N,b+block);forms=[];parts=[]
            for k in range(b,stop,chunk):
                t=min(chunk,stop-k);name='span'+str(k)
                forms.append(f'private theorem {name} : Valid ({f}) {k} {k+t} := of_span (show span ({f}) {k} {t}=true by decide +kernel)');parts.append(name)
            name=tag.lower()+str(b)
            forms.append(f'theorem {name} : Valid ({f}) {b} {stop} := '+balanced(parts))
            forms.append(f'#print axioms {name}')
            mod=write(prefix+tag+f'{b//block:03}',[data],forms)
            groups[tag].append([mod,name])
    forms=[]
    for tag,N,f in [('Cells',len(vals),'cells tables'),('Labels',90000,f'labels tables {ph}')]:
        forms.append(f'private theorem all{tag} : Valid ({f}) 0 {N} := '+balanced([name for mod,name in groups[tag]]))
    forms+=['theorem phase_excluded {y z u v w : Nat} (ay : A154258.PureGrid.GridPoint '+str(ph)+' y) (az : A154258.PureGrid.GridPoint '+str(ph)+' z)',
          '    (au : A154258.PureGrid.GridPoint '+str(ph)+' u) (av : A154258.PureGrid.GridPoint '+str(ph)+' v) (aw : A154258.PureGrid.GridPoint '+str(ph)+' w)',
          '    (lo : y+299992≤z) (hi : z≤y+486008) (a : A154258.PureGrid.Within y z 1 u) (b : A154258.PureGrid.Within y z 2 v)',
          '    (c : A154258.PureGrid.Within y z 3 w) : False := exclusions allCells allLabels ay az au av aw lo hi a b c','#print axioms phase_excluded']
    meta['groups']=groups;meta['complete']=write(prefix+'Complete',[m for data in groups.values() for m,_ in data],forms)
    (out/(prefix+'.json')).write_text(json.dumps(meta)+'\n')
    for tag,raw in fields.items():outputs[tag]=len(raw)
    print(ph,outputs,maxpairs,len(pages))
for p in range(2):generate(p)
