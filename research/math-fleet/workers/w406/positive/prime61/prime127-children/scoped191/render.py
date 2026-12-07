"""Render the complete registered prime-191 witness from original zero-price rows."""
import hashlib, json, re, sys
from pathlib import Path

template, plan, output = map(Path, sys.argv[1:])
data=template.read_text()
def git_blob(buf): return hashlib.sha1(b"blob "+str(len(buf)).encode()+b"\0"+buf).hexdigest()
if git_blob(data.encode())!="7c14a9f737c75763a522b7e8aab5193c46940dcc": raise ValueError("unexpected template")
p=json.loads(plan.read_text());gs=p['groups']; root=gs[-1]
assert p['size']==30627 and p['edges']==30626 and p['priced']==23037
assert all(g['count']<=p['bound'] and g['count']>=1 for g in gs)
def remove(s,a,b):
    start=s.index(a); end=s.index(b,start)
    return s[:start]+s[end:]
s=data.split('private def C (code : ℕ)')[0]
parent=s.splitlines()[0].replace('import OMAReductions.','')+'_H3_R1'
s=s.replace(s.splitlines()[0], 'import OMAReductions.'+parent,1)
s=remove(s,'/- Positive-row arithmetic for the 19','/- The local certificate relation')
s=remove(s,'/- Executable positive-three rows,','/- Compose independently verified chunks')
s=remove(s,'/- Check a mixed positive-three/zero-three subtree','namespace MathFleet.W114.Forest47')
s=remove(s,'abbrev Goal (n : Node)', 'structure ZeroCut')
s=remove(s,'structure PositiveCut where','private def zeroCuts')
s=remove(s,'private structure PositiveAt','def runZero ')
s=remove(s,'private abbrev positivePrices','end MathFleet.W114.Forest47')
s=remove(s,'theorem target_iff_hasWitness :','end MathFleet.W114')
s=remove(s,'structure State where','def candidate')
s=remove(s,'theorem derive_terminal ','end MathFleet.W114')
s=remove(s,'/- Product bounds for pruning','/- An induction on fuel')
s=s.replace('MathFleet.W406.StreamSubtree','MathFleet.W406.Prime191')
s=s.replace('-- Credit: @tharunekam integrated and checked the finite certificate.','-- Credit: @tharunekam reconstructed the complete registered prime-191 witness.')
pattern=r'(private def packet : Packet :=\n\s*⟨)(.*?)(,\s*\d+,\s*⟨\[)'
m=re.search(pattern,s,re.S)
assert m
terms=re.findall(r'\([BW]|0x[\da-f]+|0|\)|,',m[2])
i=0
def trim(index,stride,low,high):
    global i
    head=terms[i];i+=1
    if head=='(W':
        word=terms[i];i+=1
        result='(W '+word+')' if index*512<=high+2 and low<=(index+1)*512 else '(W 0)'
    else:
        assert head=='(B'
        a=trim(index,stride*2,low,high); b=trim(index+stride,stride*2,low,high)
        result='(W 0)' if a==b=='(W 0)' else '(B '+a+' '+b+')'
    assert terms[i]==')';i+=1
    return result
before,after=root['before'],root['after']
cut=trim(0,1,before[0]//8,(after[0]+7)//8);assert terms[i]==',';i+=1
sparse=trim(0,1,before[1],after[1]);assert i==len(terms)
s=s[:m.start(2)]+cut+',\n   '+sparse+s[m.end(2):]
factors=sorted({int(f) for g in gs for f in g['X']}); factor_indices={f:i for i,f in enumerate(factors)}
s=re.sub(r'(private def factors : Array ℕ := #\[)[^\]]+',lambda m:m[1]+','.join(map(str,factors)),s)
s+='''
private abbrev Passed (code : ℕ) (cuts : List ZeroCut) : Prop :=
  (runZero (state (decode code)) cuts packet (decode code).prior (decode code).before).1 = true

private structure Checked (code : ℕ) where
  cuts : List ZeroCut
  accepted : PLift (Passed code cuts)

private def check (code : ℕ) (cuts : List ZeroCut)
    (ok : PLift (Passed code cuts) := by
      constructor
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : Checked code := ⟨cuts,ok⟩

private def asCut {code : ℕ} (v : Checked code) : ZeroCut :=
  ⟨⟨state (decode code),verifyZeroChunk _ v.cuts packet (decode code).prior (decode code).before v.accepted.down⟩,
    (decode code).after⟩

noncomputable section

'''
def number(values):
    packed=bytearray()
    for n in values:
        assert n>=0
        while n>=128: packed.append(128+n%128); n//=128
        packed.append(n)
    return hex(int.from_bytes(packed,'little'))
def delta(pos): return 0 if pos[3]<0 else pos[3]-pos[2]+1
for i,g in enumerate(gs):
    l,b,D,xs,prior,lo,hi,deps=[g[k] for k in ['level','b','D','X','prior','before','after','deps']]
    D=int(D); xs=list(map(int,xs)); power=D.bit_length()-1
    assert b==max(xs) and D==1<<power and len(set(xs))==len(xs) and all(j<i for j in deps)
    values=[l,0,power,len(xs),*[factor_indices[f] for f in xs],prior,*lo[:3],delta(lo),
            hi[0]-lo[0],hi[1]-lo[1],hi[2]-lo[2],delta(hi)]
    s+=f"private def c{i} := check {number(values)} ["+','.join('asCut c'+str(j) for j in deps)+']\n'
xs='13,43,47,61,127,151,191'
assert root['level']==41 and root['b']==191 and root['D']=='35184372088832' and ','.join(root['X'])==xs
s+=f"""
theorem witness : MathFleet.W114.HasWitness 41 191 0 35184372088832 {{{xs}}} := by
  have valid : Valid 41 191 35184372088832 [{xs}] := (asCut c{len(gs)-1}).certified.proof
  have derived : MathFleet.W114.Derives 41 191 0 35184372088832 ([{xs}] : List ℕ).toFinset :=
    derive_of_valid (by decide) (by decide) valid
  have factors : ([{xs}] : List ℕ).toFinset = ({{{xs}}} : Finset ℕ) := by decide
  exact factors ▸ MathFleet.W114.derives_hasWitness derived

end
end MathFleet.W406.Prime191

theorem OMA.solution : OMA.{parent}.H2 := by
  change MathFleet.W114.HasWitness 41 191 0 35184372088832 {{{xs}}}
  exact MathFleet.W406.Prime191.witness
"""
buf=s.encode()
assert len(buf)<=524288, f"candidate has {len(buf)} bytes"
assert not re.search(r'\b(sorry|admit|native_decide)\b',s)
output.write_bytes(buf)
doc={k:v for k,v in p.items() if k!='groups'}
doc.update(dict(target='proofs/'+'Erdos1052.erdos_1052.'+parent.split('_erdos_1052_')[1].replace('_','.')+'.H2.lean',blob=git_blob(buf),sha256=hashlib.sha256(buf).hexdigest(),bytes=len(buf),chunks=len(gs),before=before,after=after,source_blob=git_blob(data.encode())))
print(json.dumps(doc,indent=2))
