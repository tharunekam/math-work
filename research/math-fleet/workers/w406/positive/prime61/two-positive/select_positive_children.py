"""Project the two positive-three subtrees of the prime-103 witness onto their registered child statements."""
import hashlib, json, re, sys
from pathlib import Path
from trim_packet import sparse_packet

work=Path(sys.argv[1]); out=work/'opposite'
s=(work/'lifted-H1.lean').read_text()
assert hashlib.sha256(s.encode()).hexdigest()=='dcb4bbbb9a563523183d246dc9b7072e76a0cbbfbfffee820d8f75259bd85b3f'
orig=json.loads((work/'closed-local-rows.json').read_text())['branches'][0]
factors=list(map(int,re.search(r'private def factors : Array ℕ := #\[(.*?)\]',s,re.S)[1].split(',')))
def read(word):
    n=0
    for k in range(32):
        b=word%256;word//=256;n+=(b%128)*128**k
        if b<128:return n,word
    raise ValueError('truncated integer')
def fields(n):
    while n:
        x,n=read(n)
        yield x
def pack(ns):
    bs=[]
    for n in ns:
        assert n>=0
        while n>=128:bs.append(128+n%128);n//=128
        bs.append(n)
    return hex(int.from_bytes(bytes(bs),'little'))
def cursor(b,o,t,next):return [b,o,t,(t+next-1 if next else 10**20)]
def encode_cursor(a):return [*a[:3],a[3]-a[2]+1]
parts={}; codes={}; starts={}; ends={}; kinds={}; rows={}
pattern=r'^private def a(\d+) := ([CM]) (0x[0-9a-f]+) (\[[^\]\n]*\])(?: (\[[^\]\n]*\]))?$'
for m in re.finditer(pattern,s,re.M):
    i=int(m[1]);a=list(fields(int(m[3],16)));l,c,e,n=a[:4];ids=a[4:4+n]
    prior,b,o,t,nx,db,do,dt,dn=(a[4+n:]+[0]*10)[:9]
    xs=[factors[k] for k in ids]; state=(l,max(xs),c,2**e,tuple(xs))
    starts[i]=cursor(b,o,t,nx);ends[i]=cursor(b+db,o+do,t+dt,dn);codes[i]=int(m[3],16)
    parts[i]=list(map(int,re.findall(r'a(\d+)',m[4]+(m[5] or ''))));kinds[i]=m[2]
    rows[i]=(state,prior,m[0])
assert len(rows)==2171
prefix=s[:s.index('private def a0 :=')]; module=re.search(r'^import OMAReductions\.(.+)$',prefix,re.M)[1]
prefix=prefix.replace('import OMAReductions.'+module+'\n','import OMAReductions.'+module+'_H1_R1\n',1)
summary=[]
for idx,leaf in enumerate(orig['retained_hypotheses'][:2],1):
    st=leaf['state']; depth,b,c,D,f=st['level'],st['b'],st['c'],int(st['D']),st['X']
    assert c==1
    start,stop=leaf['before'],leaf['after']; S={i for i in rows if start[0]<=starts[i][0] and ends[i][0]<=stop[0] and start[2]<=starts[i][2] and ends[i][2]<=stop[2]}
    assert all(set(parts[i])<=S for i in S)
    children=sorted(S-{v for i in S for v in parts[i]})
    if len(children)==1 and rows[children[0]][0]==(depth,b,c,D,tuple(f)):
        rid=children[0];assert starts[rid]==start and ends[rid]==stop
        new=''
    else:
        prior=orig['rows'][0]['witness']['z']
        assert all(ends[i][0]-starts[i][0]>=0 for i in children)
        rid=2171
        begin=encode_cursor(start);delta=[stop[j]-start[j] for j in range(3)]+[stop[3]-stop[2]+1]
        code=pack([depth,c,D.bit_length()-1,len(f),*[factors.index(k) for k in f],prior,*begin,*delta])
        def cs(k,fun):return '['+','.join(fun+' a'+str(p) for p in children if kinds[p]==k)+']'
        new=f'private def a{rid} := M {code} {cs("C","Z")} {cs("M","P")}\n'
    inside='\n'.join(rows[i][2] for i in sorted(S))+'\n'+new
    fs=','.join(map(str,f));listf=f'([{fs}] : List ℕ).toFinset';setf='{'+fs+'}'
    args=f'{depth} {b} {c} {D} '
    tail=f'''\ntheorem witness : MathFleet.W114.HasWitness {args}{setf} := by
  have derived : MathFleet.W114.Derives {args}{listf} := (P a{rid}).proof
  have same : {listf} = ({setf} : Finset ℕ) := by decide
  exact same ▸ MathFleet.W114.derives_hasWitness derived
end

end MathFleet.W406.StreamSubtree

theorem OMA.solution : OMA.{module}_H1_R1.H{idx} := by
  change MathFleet.W114.HasWitness {args}{setf}
  exact MathFleet.W406.StreamSubtree.witness
'''
    source=(sparse_packet(prefix,start,stop)+inside+tail).encode()
    assert len(source)<=524288 and b'sorry' not in source
    (out/f'Positive{b}.lean').write_bytes(source)
    summary.append(dict(child=idx,root=st,preorder=leaf['preorder'],states=leaf['subtree_states'],start=start,stop=stop,typed_chunks=len(S)+bool(new),original_cut_frontier=len(children),new_root=bool(new),original_checkpoint=rid,bytes=len(source),git_blob=hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest(),sha256=hashlib.sha256(source).hexdigest()))
print(json.dumps(summary,indent=2))
