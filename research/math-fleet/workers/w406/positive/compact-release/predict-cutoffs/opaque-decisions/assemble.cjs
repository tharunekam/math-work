"use strict";
function compactTheorems(src,part,rankRows, explicit=true) {
 const begin=src.lastIndexOf('namespace MathFleet.W114.Branch47Upper'),end=src.indexOf('theorem closed_45_47_1_268435456_13_19_31_43_47',begin);
 if(begin<0||end<0)throw Error('Missing original direct bridge');
 const prefix=src.slice(0,begin),header=src.slice(begin,src.indexOf('private def numbers :',begin)),tail=src.slice(end),factors=part.factors,ids=new Map(factors.map((v,i)=>[v,i])),tags=new Map(rankRows.selected);
 const lower=header+`private def readFactors : ℕ → ℕ → List ℕ × ℕ
  | 0, s => ([],s)
  | n+1, s =>
    let (rest,s') := readFactors n (s/512)
    ((factors[s%512]?).getD 0 :: rest,s')

private structure Spec where
  root : Node
  prior : ℕ
  before : Position
  after : Position

private def mkPos (offset index next : ℕ) : Position :=
  ⟨0,offset,index,if next=0 then endIndex else index+next-1⟩

private def decode (s : ℕ) : Spec :=
  let level := s%64
  let threes := (s/64)%2
  let exponent := (s/128)%256
  let len := (s/32768)%16
  let (xs,j) := readFactors len (s/1048576)
  let (prior,j) := if (s/524288)%2=0 then (0,j) else readNat j
  let offset := j%65536
  let index := (j/65536)%524288
  let (nx,j) := readNat (j/34359738368)
  let (dOffset,j) := readNat j
  let (dIndex,j) := readNat j
  let (dn,_) := readNat j
  ⟨⟨level,xs.foldl max 0,threes,2^exponent,xs⟩,prior,
    mkPos offset index nx,mkPos (offset+dOffset) (index+dIndex) dn⟩

private def state (p : Spec) : MathFleet.W114.ZeroThree.State :=
  (p.root.level,p.root.lower,p.root.scale,p.root.factors)

private structure Zero (s : ℕ) : Prop where
  proof : StateValid (state (decode s))

private structure Pos (s : ℕ) : Prop where
  proof : Goal (decode s).root

private def Z {s : ℕ} (h : Zero s) : ZeroCut :=
  ⟨⟨state (decode s),h.proof⟩,(decode s).after⟩

private def P {s : ℕ} (h : Pos s) : PositiveCut :=
  ⟨(decode s).root,h.proof,(decode s).after⟩

private theorem C {s : ℕ} (cuts : List ZeroCut)
    (ok : (runZero (state (decode s)) cuts packet (decode s).prior (decode s).before).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : Zero s :=
  ⟨verifyZeroChunk _ cuts packet (decode s).prior (decode s).before ok⟩

private abbrev runM (p : Spec) (zs : List ZeroCut) (ps : List PositiveCut) : Bool × Position :=
  runMixed zs ps packet p.root.level p.root.lower p.root.threes p.root.scale p.root.factors p.prior p.before

private theorem M {s : ℕ} (zs : List ZeroCut) (ps : List PositiveCut)
    (ok : (runM (decode s) zs ps).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 120000000 in decide +kernel) : Pos s :=
  ⟨verifyMixedChunk _ zs ps packet (decode s).prior (decode s).before ok⟩

`+(explicit?'':`local instance {s : ℕ} : Coe (Zero s) ZeroCut := ⟨Z⟩
local instance {s : ℕ} : Coe (Pos s) PositiveCut := ⟨P⟩

`);
 function uleb(n){n=BigInt(n);if(n<0n)throw Error('Negative integer');let r=0n,p=1n;do{let v=n%128n;n/=128n;r+=(v+(n?128n:0n))*p;p*=256n}while(n);return [r,p]}
 const d=(p)=>p[3]<0?0:p[3]-p[2]+1;
 function encode(c){
  const e=BigInt(c.D).toString(2).length-1,keep=tags.get(c.before[2])===2&&c.prior!=='0';
  if(c.level>=64||c.c>1||e>=256||c.xs.length>=16||1n<<BigInt(e)!==BigInt(c.D))throw Error('State overflow');
  let n=BigInt(c.level+64*c.c+128*e+32768*c.xs.length+(keep?524288:0)),p=1048576n;
  for(const x of c.xs){const v=ids.get(x);if(v===undefined||v>=512)throw Error('Unsupported factor');n+=p*BigInt(v);p*=512n}
  const append=x=>{const [a,m]=uleb(x);n+=p*a;p*=m};
  if(keep)append(c.prior);
  const lo=c.before,hi=c.after;if(lo[1]>=65536||lo[2]>=524288)throw Error('Cursor overflow');
  n+=p*BigInt(lo[1]+65536*lo[2]);p*=34359738368n;
  [d(lo),hi[1]-lo[1],hi[2]-lo[2],d(hi)].forEach(append);
  return n.toString(16);
 }
 const refs=(which,prefix)=>'['+which.map(i=>(explicit?prefix+' ':'')+'a'+i).join(',')+']';
 const lines=part.cuts.map((c,i)=>{
  const positive=c.deps.filter(j=>part.cuts[j].c),zero=c.deps.filter(j=>!part.cuts[j].c);
  return 'private lemma a'+i+' : '+(c.c?'Pos':'Zero')+' 0x'+encode(c)+' := '+(c.c?'M':'C')+' '+refs(zero,'Z')+(c.c?' '+refs(positive,'P'):'');
 });
 return prefix+lower+lines.join('\n')+'\n\n'+tail;
}
function checkAsync(s,plan,ranks) {
 const at=s.lastIndexOf('namespace MathFleet.W114.Branch47Upper'),area=s.slice(at);const fs=area.match(/private def factors : Array ℕ := #\[([\d,]+)\]/)[1].split(',');if(fs.join()!==plan.factors.join())throw Error('Factor inventory differs');
 const lookup=new Map(ranks.selected);
 const lines=area.matchAll(/^private lemma a(\d+) : (Zero|Pos) 0x([0-9a-f]+) := ([CM]) \[([^\]]*)\](?: \[([^\]]*)\])?$/gm);let count=0,positive=0,total=0,explicitChildren=0,prior=0;
 for(const t of lines){
  const i=Number(t[1]),b=plan.cuts[i];let v=BigInt('0x'+t[3]);
  const grab=n=>{let p=1n<<BigInt(n),r=Number(v%p);v/=p;return r};
  const read=()=>{let r=0n,p=1n;for(let j=0;j<32;j++){const byte=grab(8);r+=BigInt(byte%128)*p;p*=128n;if(byte<128)return r}throw Error('unterminated field')};
  const l=grab(6),c=grab(1),e=grab(8),n=grab(4),flag=grab(1),xs=Array.from({length:n},()=>fs[grab(9)]);
  const parent=flag?read():0n,byte=grab(16),index=grab(19),nx=Number(read()),dbyte=Number(read()),dindex=Number(read()),dn=Number(read());
  const next=(j,d)=>d?j+d-1:-1,lo=[byte,index,next(index,nx)],hi=[byte+dbyte,index+dindex,next(index+dindex,dn)];
  const refs=(text,prefix)=>text?text.split(',').map(v=>{const m=v.match(/^(Z|P) a(\d+)$/);if(!m||m[1]!==prefix)throw Error('Incorrect typed dependency');return Number(m[2])}):[];
  const z=refs(t[5],'Z'),p=refs(t[6],'P');
  if(i!==count++||l!==b.level||c!==b.c||(c?'Pos':'Zero')!==t[2]||(c?'M':'C')!==t[4]||String(1n<<BigInt(e))!==b.D||xs.join()!==b.xs.join()||v!==0n||
   parent!==BigInt(lookup.get(b.before[2])===2?b.prior:0)||lo.join()!==b.before.slice(1).join()||hi.join()!==b.after.slice(1).join()||
   z.join()!==b.deps.filter(j=>!plan.cuts[j].c).join()||p.join()!==b.deps.filter(j=>plan.cuts[j].c).join()||b.deps.some(j=>j>=i))throw Error('Payload mismatch '+i);
  positive+=c?1:0;total+=b.size;prior+=flag;explicitChildren+=z.length+p.length;
 }
 if(count!==plan.cuts.length||total!==369516||explicitChildren!==count-1||!area.includes('have h := a'+(count-1)+'.proof')||/\b(sorry|admit|axiom|native_decide)\b/.test(s))throw Error('Invalid complete finite target');
 return {decisions:count,zero:count-positive,positive,explicit_typed_dependencies:explicitChildren,all_original_states:total,maximum_local_states:plan.max,nonzero_parent_cursors:prior,bytes:unescape(encodeURIComponent(s)).length};
}
module.exports={compactTheorems,checkAsync};
