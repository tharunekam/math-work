"use strict";

const {decode, key, sorted, orderedChildren, comp} = require("./emit_zero_chunks.cjs");
function firstRows(st,z,H,M){
 const floor=(2n*M+H-2n)/(H-1n), uses=[];
 function walk(i,p,mask,n) {
   if(i===st.xs.length){
     if(!n)return;
     const v0=2n*p, ratio=(z+v0)/v0, shift=BigInt(ratio.toString(2).length-1);
     let v=v0<<shift;if(v<z+1n)v*=2n;
     for(;v-1n<=H;v*=2n) {
       if(BigInt(n)*floor*(v-2n)>=2n*M)return;
       if(!comp(v-1n)){uses.push({q:v-1n,mask,n});return;}
     }
     return;
   }
   walk(i+1,p,mask,n);
   const fp=p*BigInt(st.xs[i]);if(2n*fp-1n<=H)walk(i+1,fp,mask+2**i,n+1);
 }
 walk(0,1n,0,0);return uses.sort((a,b)=>a.q<b.q?-1:a.q>b.q?1:0);
}
function priceRows(st,w,mode){
 const z=BigInt(w[0]),H=BigInt(w[1]),M=BigInt(w[3]);
 const floor=(2n*M+H-2n)/(H-1n), a=st.xs.map(()=>floor);
 if(mode===1)return a;
 for(const t of firstRows(st,z,H,M)){
   const ids=st.xs.map((_,i)=>i).filter(i=>(t.mask & 2**i));
   const sum=ids.reduce((s,i)=>s+a[i],0n),den=t.q-1n;
   if(sum*den>=2n*M)continue;
   if(mode===0){
     const share=(2n*M+den*BigInt(ids.length)-1n)/(den*BigInt(ids.length));
     for(const i of ids)if(a[i]<share)a[i]=share;
   }else if(mode===2||mode===3){
     ids.sort((i,j)=>BigInt(st.xs[i])<BigInt(st.xs[j])?-1:1); const idx=mode===2?ids[0]:ids.at(-1);a[idx]+=(2n*M+den-1n)/den-sum;
   }
 }
 return a;
}
function inBudget(st,w,a){
 const [zn,hn,e,mn]=w,z=BigInt(zn),H=BigInt(hn),M=BigInt(mn);
 const E=3n*((1n<<BigInt(e))-2n),t=6n*st.xs.reduce((p,f)=>p*BigInt(f),1n),D=BigInt(st.D);
 const bound=6n*z-1n, min=bound<H?bound:H,cap=min>2097153n?min:2097153n;
 const P=2n**100n,s=a.reduce((x,y)=>x+y,0n);
 return ((E*M*t+8n*cap*M*t+s*cap*E*t)*P+cap*E*M*t)<(t-D)*cap*E*M*P;
}
function makeCompact(dictionary,roots,capacity=160) {
  const chunks=[], outputRoots=[],values=[],literals=[];
  const N=(v)=>BigInt(v), qceil=(a,b)=>(a+b-1n)/b;
  const list=xs=>'['+xs.join(',')+']';
  function compactRow(st,w){
    const z=N(w[0]),H=N(w[1]),M=N(w[3]),K2=6n*st.xs.reduce((a,p)=>a*N(p),1n),gap=K2-N(st.D);
    const inv=qceil(K2,gap);
    if(M!==1n<<BigInt(inv.toString(2).length+23))throw Error('unexpected dyadic scale');
    const base=[1024n,4n*(N(st.b)+1n),qceil(128n*BigInt(st.xs.length+1)*K2,gap)].reduce((x,y)=>x>y?x:y);
    if(H!==base&&H!==16n*base)throw Error('unexpected horizon');
    let ztag=0;
    if(z!==N(st.b)+1n) {
      let i=values.indexOf(String(z));if(i<0){i=values.length;values.push(String(z));}
      ztag=i+1;if(ztag>=256)throw Error('z table exceeds 8-bit limit');
    }
    const mode=[0,2,3].find(m=>inBudget(st,w,priceRows(st,w,m)));
    let sym=mode===0?0:mode===2?1:mode===3?2:3;
    const head=ztag+256*sym+(H===base?0:1024);
    if(mode!==undefined)return [[11,head]];
    const sx=sorted(st.xs);
    const literal=st.xs.map(x=>w[5][sx.indexOf(x)]);
    const idx=literals.length;literals.push(literal);
    if(idx>=64)throw Error('literal table exceeds six bits');
    return [[11,head],[6,idx]];
  }
  function materialize(t) {
    const refs=[], atoms=[];
    function visit(t) {
      if(t.ref!==undefined){refs.push(t.ref);return;}
      if(t.w===0)return;
      atoms.push(...compactRow(t.st,t.w));t.children.forEach(visit);
    }
    visit(t);let packed=0n;for(let i=atoms.length-1;i>=0;--i)packed=(packed<<BigInt(atoms[i][0]))+N(atoms[i][1]);
    const ref=chunks.length;chunks.push({st:t.st,refs,packed:String(packed),n:t.n});return{st:t.st,n:0,ref};
  }
  function build(st,up){
    const r=dictionary.get(key(st));if(!r)throw Error('lost child');
    const w=r.w,children=w===0?[]:orderedChildren(st,w[0]).map(s=>build(s,false));
    const t={st,w,children,n:1+children.reduce((x,c)=>x+c.n,0)};
    return up||t.n>=capacity?materialize(t):t;
  }
  for(const s of roots)outputRoots.push(build(s,true).ref);
  const lines=['import MathFleet.W114.CompactPrices','','/-! State-dependent certificate for the zero-three descendants of 43 to 61. -/',
   'namespace MathFleet.W114.ZeroThree.Branch61Compact','open MathFleet.W114.ZeroThree','',
   'private def cutoffs : Array ℕ := #'+list(values),
   'private def explicitPrices : Array (List ℕ) := #'+list(literals.map(list)),'',
   'private def rowPolicy : Policy ℕ := fun s _ cursor =>',
   '  let head := cursor % 2048',
   '  let next := cursor / 2048',
   '  let code := head % 256',
   '  let mode := (head / 256) % 4',
   '  let b := s.2.1',
   '  let D := s.2.2.1',
   '  let xs := s.2.2.2',
   '  let z := if code = 0 then b+1 else (cutoffs[code-1]?).getD 0',
   '  let H := baseHorizon b D xs * (if head < 1024 then 1 else 16)',
   '  let scale := priceScale D xs',
   '  if mode = 3 then',
   '    (⟨z,H,scale,(explicitPrices[next%64]?).getD []⟩, next/64)',
   '  else',
   '    let a := recoverPrices xs z H scale (if mode = 0 then 0 else mode+1)',
   '    (⟨z,H,scale,a⟩,next)',''];
  for(const [i,v] of chunks.entries()){
    const s=v.st, tuple='('+[s.l,s.b,s.D,list(s.xs)].join(',')+')';
    lines.push('private def s'+i+' : State := '+tuple,
      'set_option maxRecDepth 32768 in',
      'set_option maxHeartbeats 10000000 in',
      'private theorem v'+i+' : StateValid s'+i+' :=',
      '  verifyPolicyChunk s'+i+' '+list(v.refs.map(j=>'⟨s'+j+',v'+j+'⟩'))+' rowPolicy 0 '+v.packed+' (by decide +kernel)','');
  }
  for(const i of outputRoots){const st=chunks[i].st,fs='{'+st.xs.join(',')+'}';
    lines.push('theorem closed_'+key(st)+' : MathFleet.W114.Derives '+[st.l,st.b,0,st.D,fs].join(' ')+' := by',
      '  have hs : Valid '+[st.l,st.b,st.D,list(st.xs)].join(' ')+' := v'+i,
      '  have heq : ('+list(st.xs)+' : List ℕ).toFinset = ('+fs+' : Finset ℕ) := by decide',
      '  rw [← heq]','  exact derive_of_valid (by decide) (by decide) hs','');
  }
  lines.push('end MathFleet.W114.ZeroThree.Branch61Compact','');
  return {src:lines.join('\n'),stats:{values:values.length,literals:literals.length,chunks:chunks.map(x=>x.n)}};
}

if (require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const input = fs.readFileSync(path.join(__dirname, "branch61-certificate.jsonl"), "utf8");
  const root = {l:45, b:61, c:2, D:"33554432", xs:[13,19,43,61]};
  const {dict, roots} = decode(input, root);
  process.stdout.write(makeCompact(dict, roots).src);
}
