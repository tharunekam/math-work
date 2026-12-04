"""Read the existing n18 census, independently verify its 7254 derivative inputs and build Lean data."""
from pathlib import Path
import gzip,json,re,hashlib,math
from array import array
p=Path(__file__).resolve().parent;old=p.parent/'n20';W=18;Q=1<<W;M=Q-1;red=39;MOD=Q|red;B=512
src=Path('root_cubic/census18_rows.txt.gz');data=gzip.decompress(src.read_bytes());rows=[tuple(map(int,s.split())) for s in data.splitlines()]
assert len(rows)==1209 and [d for d,*_ in rows]==sorted({d for d,*_ in rows})
def mul(a,b):
    z=0
    while b:
        if b&1:z^=a
        a<<=1;b>>=1
    while z.bit_length()>W:z^=MOD<<(z.bit_length()-W-1)
    return z
def pw(a,b):
    v=1
    while b:
        if b&1:v=mul(v,a)
        a=mul(a,a);b>>=1
    return v
def rot(a,k):return (a<<k)%M
ex=array('I');logs=array('I',[M])*Q;x=1
for i in range(M):
    assert logs[x]==M; ex.append(x);logs[x]=i;x=(x<<1)^(MOD if x&(Q>>1) else 0)
assert x==1 and pw(2,Q)==2
lo=list(ex[:B]);hi=[ex[B*i] for i in range(B)]
def word(e): return mul(lo[e%B],hi[e//B])
for i in range(B-1):assert lo[i+1]==mul(lo[i],2) and hi[i+1]==mul(hi[i],hi[1])
assert hi[1]==pw(2,B)
output=[]
for d,v,b,*us in rows:
    assert d>0 and math.gcd(d,M)==1 and min(rot(pow(d,-1,M),i) for i in range(W))==v
    assert us==sorted(us) and all(0<=u<Q and u%2==0 for u in us) and len(set(us))==3
    pairs=[]
    for u in us:
        # Recheck both members, not just their generator logs or the recorded b.
        for a in (u,u^1):assert pw(a,d)^pw(a^1,d)==b
        l,t=logs[u],logs[u^1]
        assert (u==0 if l==M else word(l)==u) and (u==1 if t==M else word(t)==u^1)
        assert (0 if l==M else word((l*d)%M))^(0 if t==M else word((t*d)%M))==b
        pairs.append((u,l,t))
    output.append((d,b,pairs))
out=''.join(json.dumps(r,separators=(',',':'))+'\n' for r in output);(p/'log-annotated.jsonl').write_text(out)
pack=lambda vals:hex(sum(x<<(W*i) for i,x in enumerate(vals)))
(p/'reference-code.txt').write_text(pack([r[0] for r in rows])+'\n')
primes=[3,7,19,73];assert 3**3*7*19*73==M
certs=[(q,pw(pw(2,M//q)^1,M-1)) for q in primes]
for q,v in certs:assert mul(pw(2,M//q)^1,v)==1
def rep(t,mapper):
    pat=r'(?<![A-Za-z0-9_])(?:'+'|'.join(sorted(mapper,key=len,reverse=True))+r')(?![A-Za-z0-9_])'
    return re.sub(pat,lambda m:str(mapper[m[0]]),t)
s=(old/'PackedLog20.lean.in').read_text().replace('Twenty','Eighteen').replace('twenty','eighteen').replace('packed20','packed18').replace('PackedModel20','PackedModel18')
s=rep(s,{'20':18,'9':39,'1024':512,'1048575':M,'1048576':Q,'286979':hi[1],'11':10}).replace('LO_DIGITS',pack(lo)).replace('HI_DIGITS',pack(hi)).replace('GF(2²⁰) use X²⁰+X³+1','GF(2¹⁸) use X¹⁸+X⁵+X²+X+1')
(p/'PackedLog18.lean').write_text(s)
s=(old/'LogCollision20.lean').read_text().replace('Twenty','Eighteen').replace('twenty','eighteen').replace('PackedLog20','PackedLog18').replace('packed20','packed18')
s=rep(s,{'20':18,'9':39,'1048575':M,'1048576':Q});(p/'LogCollision18.lean').write_text(s)
q='''import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PackedPrimitive
import Mathlib

namespace MathFleet.W23.A401119

def packed18OrderChecks : List (ℕ × ℕ) :=
  ['''+','.join(f'({q},{v})' for q,v in certs)+''']

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed18_model_checks :
    packedPow 18 39 2 19 (2^18)=2 ∧ packedPow 18 39 2 18 262143=1 ∧
      packed18OrderChecks.all (fun pt =>
        packedMul 18 39 ((packedPow 18 39 2 18 (262143/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

theorem packed18_prime_check_index {p : ℕ} (hp : p.Prime) (hd : p∣262143) :
    ∃ v : ℕ, (p,v)∈packed18OrderChecks := by
  have hh := hp.mem_primeFactors hd (by decide : (262143 : ℕ)≠0)
  have ht : (262143 : ℕ).primeFactors={3,7,19,73} := by decide +kernel
  rw [ht] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl
'''+''.join(f'  · exact ⟨{v},by decide⟩\n' for _,v in certs)+''' 
theorem packed18_canonical_model :
    ∃ z : GaloisField 2 18, z^18=packedValue z 18 39 ∧
      Function.Bijective (fun a : Fin (2^18) => packedValue z 18 a.val) := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob (n:=18) (red:=39) (by decide)
    packed18_model_checks.1
  have ho := packed_model_order_of_certificates (by decide : 2≤18) z hz
    packed18_model_checks.2.1 (by
      intro p hp hd
      obtain ⟨v,hv⟩ := packed18_prime_check_index hp hd
      exact ⟨v,beq_iff_eq.mp (List.all_eq_true.mp packed18_model_checks.2.2 (p,v) hv)⟩)
  exact ⟨z,hz,packed_model_bijective (by decide : 2≤18) z hz ho⟩

end MathFleet.W23.A401119
''';(p/'PackedModel18.lean').write_text(q)
receipt=dict(source=src.as_posix(),source_gzip_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),source_plain_sha256=hashlib.sha256(data).hexdigest(),raw_log_sha256=hashlib.sha256(out.encode()).hexdigest(),modulus=MOD,red=red,primitive=2,primitive_order=M,order_check=certs,window=B,jump=hi[1],rows=len(rows),independent_power_derivative_checks=len(rows)*6,word_members_bound=len(rows)*6,reciprocal_column_verified=True,method='Read only the existing census. Carryless multiplication followed by polynomial long division, independent of the source C++ log-power method; no derivative survey.',lean_checked=False)
(p/'replay.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt)
