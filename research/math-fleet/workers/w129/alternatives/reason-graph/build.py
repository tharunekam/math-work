"""Assemble H4 with its DFS resolution evidence. All decoded hints go through W93Rup."""
from hashlib import sha256
from pathlib import Path
from math import comb
import argparse,json,re,sys
R=Path(__file__).resolve().parent
W=R.parents[1]
sys.path.insert(0,str(W/'lean'))
from assemble import shards
from geometric_cnf import instance, FIXED

KINDS=[('packet',4,8),('noTrue5',5,1),('noFalse6',6,1),('joined44',2,1),
       ('joined35',2,1),('end3True',3,1),('end4True',4,1),('end4False',4,1),('end5False',5,1)]

def rank(points):return sum(comb(v,j) for j,v in enumerate(points,1))

def unrank(size,value):
    result=[]
    for v in range(15,-1,-1):
        if len(result)<size:
            r=comb(v,size-len(result))
            if value>=r:result.append(v);value-=r
    assert not value and len(result)==size
    return result[::-1]

def asset(name,words):
    # Balanced page selection keeps each numeral array small in the kernel.
    pages=[words[i:i+48] for i in range(0,len(words),48)]
    def cond(a,b):
        if b==a+1:return name+str(a)
        m=(a+b)//2
        return f'(if i < {48*m} then {cond(a,m)} else {cond(m,b)})'
    arrays=''.join(f"def {name}{i} : Array Nat := #["+','.join(map(hex,row))+"]\n" for i,row in enumerate(pages))
    return arrays+f"def {name} (i : Nat) : Nat := {cond(0,len(pages))}.getD (i % 48) 0\n"

def geometry(inputbits):
    _,clauses=instance();kept=int.from_bytes(inputbits,'little')
    starts={};base=0
    for name,k,m in KINDS:starts[name]=base;base+=comb(16,k)*m
    starts['unit']=base
    codes=[];body=[]
    for i,(key,_) in enumerate(clauses):
        if not kept>>i&1:continue
        name,*args=key
        if name=='unit':code=starts[name]+FIXED.index(tuple(args))
        elif name=='packet':
            q=rank(args[:4]);assert unrank(4,q)==args[:4]
            code=starts[name]+8*q+2*args[4]+int(args[5])
        else:
            q=rank(args);assert unrank(len(args),q)==args
            code=starts[name]+q
        codes.append(code)
    assert len(codes)==9540 and len(set(codes))==9540 and max(codes)<65536
    words=[sum(v<<(16*i) for i,v in enumerate(codes[k:k+64])) for k in range(0,len(codes),64)]
    s=asset('inputWord',words)+'''
def inputCode (i : Nat) : Nat := ((inputWord (i / 64)) >>> (16*(i%64))) % 65536

def pointOf (n : Nat) : Fin 16 := ⟨n % 16,Nat.mod_lt _ (by decide)⟩

def pickPoints : Nat → Nat → Nat → List (Fin 16)
  | 0, _, _ => []
  | v+1, k, q =>
    if k = 0 then [] else
    let c := Nat.choose v k
    if c ≤ q then pointOf v :: pickPoints v (k-1) (q-c)
    else pickPoints v k q

def pointsAt (k q : Nat) := (pickPoints 16 k q).reverse

def selectedRule (code : Nat) : W40Rules.Rule :=
'''
    for name,k,m in KINDS:
        start=starts[name];stop=start+comb(16,k)*m
        starter=f'(code-{start})'
        if m!=1:starter+=f'/{m}'
        s+=f'  if code < {stop} then\n    let pts := pointsAt {k} ({starter})\n'
        args=' '.join(f'(pts.getD {i} 0)' for i in range(k))
        if name=='packet':args+=' ⟨(code/2)%4, Nat.mod_lt _ (by decide)⟩ (decide (code%2=1))'
        s+=f'    .{name} {args}\n  else\n'
    s+='    match code-'+str(base)+' with\n'
    for i,(a,b,c,positive) in enumerate(FIXED):
        s+=f'    | {i if i<len(FIXED)-1 else "_"} => .unit {a} {b} {c} {str(positive).lower()}\n'
    s+='''
def physicalAtom : W40Atoms.Atom → Nat
  | .inl (a,b,c) => 256*a.val + 16*b.val + c.val
  | .inr (k,a,b) => 4096 + 256*k.val + 16*a.val + b.val

def inputClause (i : Nat) : List Nat :=
  (selectedRule (inputCode i)).clause.map fun (v,b) =>
    2*physicalAtom v + (if b then 1 else 0)
'''
    return s.replace("  else\n  if", "  else if")

def build(source,stream,initial,out):
    old=source.read_text()
    original=old[:old.index('def lit0 :')]
    start=original.index('Its numeric data')
    end=original.index('-/',start)
    # Credit the original W40 and W93 semantic arguments already present in the header.
    original=original[:start]+'The numeric certificate recovers clauses and their unit reasons from a depth-first walk.\n'+original[end:]
    packet=stream.read_bytes();assert sha256(packet).hexdigest()=='f990e8eb9419ba826fe2e63da3575217c97a9b206fdd670082058972989fa388'
    reverse=[int(f'{k:08b}'[::-1],2) for k in range(256)]
    body=geometry(initial.read_bytes())
    words=[int.from_bytes(bytes(reverse[v] for v in packet[i:i+128]),'little') for i in range(0,len(packet),128)]
    body+=asset('graphWord',words)
    decode=(R/'ReasonGraph.lean.in').read_text().replace('(graphWords.getD (i / 1024) 0)','(graphWord (i / 1024))')
    body+=decode
    group=128;chunks=(11470+group-1)//group
    body+='\ndef graphStage0 := beginStore\n'
    for z in range(chunks):
        count=min(group,11470-z*group)
        body+=f'def graphStage{z+1} := decodeMany {count} graphStage{z}\n'
    def choose(lo,hi):
        if hi-lo==1:return f'graphStage{lo+1}'
        mid=(lo+hi)//2;return f'(if i < {9540+group*mid} then {choose(lo,mid)} else {choose(mid,hi)})'
    body+='def stageFor (i : Nat) : RowStore := '+choose(0,chunks)+'\n'
    body+='def db (i : Nat) := if i < 9540 then inputClause i else (stageFor i).clauses.getD i []\n'
    body+='def hints (i : Nat) := (stageFor i).learnedHints.getD (i-9540) []\n'
    check=old[old.index('def rowOK ('):old.index('set_option maxRecDepth 100000 in')]
    proofs,proof=shards(9540,21010,192,False)
    unsat=f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ i, i < 9540 → W93Rup.Satisfied p (db i)) : False := by
  have hx := W93Rup.replay (last := 21009) hop inputs (fun i lo hi => {proof} i lo (by omega)) 21009 (by decide)
  have he : db 21009 = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx; simp at hi
end W129Proof
'''
    geom=old[old.index('namespace W129Geom'):old.index('set_option maxRecDepth 50000 in')]
    geom=re.sub(r'^def physical : Array Nat := #\[.*\]\n','',geom,flags=re.M).replace('let n := physical.getD i 0','let n := i')
    sproofs,sproof=shards(0,9540,192,True)
    tail=old[old.index('theorem finiteOutcome (h'):]
    a=tail.index('((sourceJoin ');b=tail.index(' i (Nat.zero_le i) hi)',a)
    tail=tail[:a]+'('+sproof+tail[b:]
    src=original+body+check+proofs+unsat+geom+sproofs+tail
    out.write_text(src)
    print('source bytes',len(src.encode()),'sha',sha256(src.encode()).hexdigest(),'flat code sections',len(original),len(body),len(check),len(proofs),len(unsat),len(geom),len(sproofs),len(tail))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for v in ['template','stream','initial','output']:p.add_argument(v,type=Path)
    a=p.parse_args();build(a.template,a.stream,a.initial,a.output)
