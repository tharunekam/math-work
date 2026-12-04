// OEIS A401119 bounded n=26 signed-binary-weight<=4 candidate screen.
// Reproduce: node sparse26-weight4-research.cjs > sparse26-weight4-results.json
// No packages or network required. Code-only arithmetic, no Lean claim.
// The norm-family exclusion used to select candidates is separately archived
// in math-work commit 9786edbae635c4aad093e0ec3befca1d6bf066cc.
// Independently verifies each of the 27 new six-input witnesses.
"use strict";
function subfieldScreen(m) {
  const q = 2 ** m, order = q - 1;
  function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
  function inverse(a,M){let r0=M,r1=a,s0=0,s1=1;while(r1){const k=Math.floor(r0/r1);[r0,r1]=[r1,r0-k*r1];[s0,s1]=[s1,s0-k*s1];}if(r0!==1)throw Error("not a unit");return (s0%M+M)%M;}
  function field(poly){
    const exp=new Uint16Array(2*order), log=new Int32Array(q); log.fill(-1);
    let x=1;
    for(let k=0;k<order;k++){
      if(!x||log[x]>=0)return null;
      exp[k]=x;log[x]=k;x<<=1;if(x&q)x^=poly;
    }
    if(x!==1)return null;
    for(let k=0;k<order;k++)exp[k+order]=exp[k];
    const square=new Uint16Array(q);
    for(let x=1;x<q;x++)square[x]=exp[2*log[x]];
    return {poly,m,q,order,exp,log,square};
  }
  let F=null;for(let p=q+1;p<2*q;p+=2){F=field(p);if(F)break;}
  if(!F)throw Error("no primitive polynomial");
  function members(d){
    const out=new Set();
    for(const start of [d,inverse(d,order)]){
      let e=start;do {out.add(e);e=2*e%order;}while(e!==start);
    }
    return [...out].sort((a,b)=>a-b);
  }
  const seen=new Uint8Array(order), rows=[], passes=[];
  let eligible=0, covered=0;
  for(let d=1;d<order;d++)if(gcd(d,order)===1)eligible++;
  for(let d=1;d<order;d++){
    if(seen[d]||gcd(d,order)!==1)continue;
    const ds=members(d);
    for(const e of ds){if(seen[e])throw Error("overlapping group");seen[e]=1;covered++;}
    const counts=new Uint8Array(q), first=new Uint16Array(q),second=new Uint16Array(q);
    let maxPairs=0,witness=null,pairsTested=0;
    for(let x=0;x<q;x+=2){
      const fx=x===0?0:F.exp[(F.log[x]*d)%order];
      const y=x^1,fy=F.exp[(F.log[y]*d)%order], b=fx^fy;
      pairsTested++;
      if(counts[b]===0)first[b]=x;
      if(counts[b]===1)second[b]=x;
      counts[b]++;
      if(counts[b]>maxPairs)maxPairs=counts[b];
      if(counts[b]===3){witness={output:b,pair_representatives:[first[b],second[b],x]};break;}
    }
    const row={representative:d,members:ds,pairs_tested:pairsTested,result:witness?"REJECT_AT_LEAST_SIX":"COMPLETE_DU_AT_MOST_FOUR",max_pair_count:maxPairs,witness};
    rows.push(row);
    if(!witness)passes.push({representative:d,members:ds,differential_uniformity:2*maxPairs});
  }
  if(covered!==eligible)throw Error("incomplete coverage");
  return {field:{m,q,order,primitive_polynomial:F.poly,primitive_polynomial_hex:"0x"+F.poly.toString(16),exp:Array.from(F.exp),log:Array.from(F.log),square:Array.from(F.square)},report:{scope:"Complete ordinary differential-uniformity-at-most-four screen of permutation powers in GF(2^13), grouped by Frobenius and modular inversion. Untrusted computation, not a Lean certificate.",m,primitive_polynomial:F.poly,eligible_exponents:eligible,covered_exponents:covered,classes_tested:rows.length,passes,rows}};
}

function normSubfieldFilter(field,screen) {
  const {m,q,order}=field, exp=Uint16Array.from(field.exp), log=Int32Array.from(field.log),sq=Uint16Array.from(field.square);
  function mul(a,b){return a&&b?exp[log[a]+log[b]]:0;}
  function inverse(a,M){let r0=M,r1=a,s0=0,s1=1;while(r1){const k=Math.floor(r0/r1);[r0,r1]=[r1,r0-k*r1];[s0,s1]=[s1,s0-k*s1];}if(r0!==1)throw Error("not a unit");return (s0%M+M)%M;}
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
  const n=2*m, M=q*q-1, normIndices=new Set(), standardOrbits=new Map();
  function addStandard(d,label){
    let e=d,rep=d;
    for(let k=0;k<n;k++){rep=Math.min(rep,e);if(e%(q+1)===1)normIndices.add((e-1)/(q+1));e=2*e%M;}
    if(!standardOrbits.has(rep))standardOrbits.set(rep,[]);
    standardOrbits.get(rep).push({d,label});
  }
  addStandard(M-1,"inverse");
  for(let r=1;r<m;r++)if(gcd(r,n)===2){
    const G=2**r+1,K=2**(2*r)-2**r+1;
    addStandard(G,"Gold r="+r);addStandard(inverse(G,M),"Gold inverse r="+r);
    addStandard(K,"Kasami r="+r);addStandard(inverse(K,M),"Kasami inverse r="+r);
  }
  const indices=[...new Set(screen.passes.flatMap(p=>p.members.map(h=>((h-1)*((order+1)/2))%order)))].sort((a,b)=>a-b);
  const rows=[];
  for(const i of indices){
    const power=new Uint16Array(q);
    for(let a=1;a<q;a++)power[a]=exp[(log[a]*i)%order];
    const counts=new Uint8Array(q),first=new Uint32Array(q),second=new Uint32Array(q);
    let tested=0,witness=null;
    outer:for(const B of [0,1])for(let A=0;A<q;A+=2){
      const v=sq[A]^mul(A,B)^sq[B], w=v^B^1, s=power[v]^power[w];
      const outA=mul(A,s)^power[w],outB=mul(B,s),x=A|(B<<m);
      if(outB!==0)throw Error("unexpected non-subfield output");
      tested++;
      if(counts[outA]===0)first[outA]=x;
      if(counts[outA]===1)second[outA]=x;
      counts[outA]++;
      if(counts[outA]===3){witness={output:outA,pair_representatives:[first[outA],second[outA],x]};break outer;}
    }
    rows.push({i,exponent:i*(q+1)+1,restriction_exponent:(2*i+1)%order,known_standard_family:normIndices.has(i),pairs_tested:tested,result:witness?"REJECT_AT_LEAST_SIX":"SURVIVES_SUBFIELD_OUTPUT_FILTER",witness});
  }
  return {scope:"n=26 norm-scaling exponents d=i(2^13+1)+1. Exact derivative scan for relative trace B=0 or1 only; survivors are not certified DU4.",m,n,extension_polynomial:"u^2+u+1",absolute_trace_of_one:m%2,subfield_primitive_polynomial:field.primitive_polynomial,candidate_count:indices.length,known_standard_norm_indices:[...normIndices].sort((a,b)=>a-b),standard_orbits:[...standardOrbits].sort((a,b)=>a[0]-b[0]).map(([representative,members])=>({representative,members})),rows};
}

function normInputSample(field, count) {
  const {m}=field,n=2*m,q=2**m,sq=Uint16Array.from(field.square);
  const pairMask=2**(n-1)-1, aMask=2**(m-1)-1, multiplier=0x009e3779;
  const seen=new Set(), inputs=[];
  let generated=0;
  while(inputs.length<count){
    const j=Math.imul(generated,multiplier)&pairMask;generated++;
    const A=(j&aMask)*2,B=j>>>(m-1);if(B<2)continue;
    let a=A,b=B,best=(a|(b<<m))&~1;
    for(let k=1;k<n;k++){const sb=sq[b];a=sq[a]^sb;b=sb;best=Math.min(best,(a|(b<<m))&~1);}
    if(!seen.has(best)){seen.add(best);inputs.push(best);}
  }
  return {parameters:{count,n,m,multiplier,multiplier_hex:"0x009e3779",start:0,pair_index_modulus:2**(n-1),pair_generation:"j = Math.imul(ordinal, multiplier) & (2^(n-1)-1); A=2*(j mod 2^(m-1)), B=floor(j/2^(m-1)); exclude B<2; canonicalize input under Frobenius and +1; deduplicate",generated_raw_pairs:generated},inputs};
}

function sparse26Inventory(screen,known) {
const n=26,M=2**n-1,q=8192,m=13;
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function inv(a){let t=0,nt=1,r=M,nr=a;while(nr){const k=Math.floor(r/nr);[t,nt]=[nt,t-k*nt];[r,nr]=[nr,r-k*nr];}if(r!==1)throw Error("nonunit");return (t%M+M)%M;}
function frob(d){let b=d;for(let k=1,x=d;k<n;k++){x=x*2%M;if(x<b)b=x;}return b;}
function paircanon(d){return Math.min(frob(d),frob(inv(d)));}
const subOK=new Set(screen.passes.flatMap(p=>p.members));
const standard=new Set(known.standard_orbits.map(p=>p.representative));
const generated=new Map();
function visit(bits,start,weight){if(bits.length){const v=bits.reduce((s,k)=>s+2**k,0);for(const sign of[1,-1]){const d=sign===1?v:M-v;if(gcd(d,M)!==1)continue;const c=paircanon(d),old=generated.get(c);if(!old||bits.length<old.weight||(bits.length===old.weight&&d<old.exponent))generated.set(c,{representative:c,exponent:d,sign,weight:bits.length,bits:[...bits],restriction:d%(q-1)});}}if(bits.length===weight)return;for(let k=start;k<n;k++)visit([...bits,k],k+1,weight);}
visit([],0,4);
let standardCount=0,subfieldRejected=0,normCovered=0;
const candidates=[];
for(const row of generated.values()){
 if(standard.has(frob(row.exponent))||standard.has(frob(inv(row.exponent)))){standardCount++;continue;}
 if(!subOK.has(row.restriction)){subfieldRejected++;continue;}
 let norm=false;for(const base of[row.exponent,inv(row.exponent)]){let x=base;for(let k=0;k<n;k++){if(x%(q+1)===1){norm=true;break;}x=x*2%M;}if(norm)break;}
 if(norm){normCovered++;continue;}
 candidates.push(row);
}
candidates.sort((a,b)=>a.weight-b.weight||a.sign-b.sign||a.exponent-b.exponent);
return {n,max_signed_binary_weight:4,equivalence:"Frobenius and inversion for inventory only",all_classes:generated.size,standard_classes_excluded:standardCount,subfield_classes_excluded:subfieldRejected,already_norm_covered_classes_excluded:normCovered,candidate_count:candidates.length,candidates};
}

function sparseCollisionBatch(field,sample,candidates,limit) {
 const {m,q}=field,n=2*m,exp=Uint16Array.from(field.exp),log=Int32Array.from(field.log),sq=Uint16Array.from(field.square),mask=q-1,rows=[];
 function mul13(a,b){return a&&b?exp[log[a]+log[b]]:0;}
 function mul(x,y){const a=x&mask,b=x>>>m,c=y&mask,d=y>>>m,ac=mul13(a,c),bd=mul13(b,d);return(ac^bd)|((mul13(a^b,c^d)^ac)<<m);}
 function square(x){const b=sq[x>>>m];return(sq[x&mask]^b)|(b<<m);}
 function inverse(x){if(!x)return 0;const a=x&mask,b=x>>>m,norm=sq[a]^mul13(a,b)^sq[b],iv=exp[field.order-log[norm]];return mul13(a^b,iv)|(mul13(b,iv)<<m);}
 function powSparse(x,row){let p=1,y=x,k=0;for(const bit of row.bits){while(k<bit){y=square(y);k++;}p=mul(p,y);}return row.sign<0?inverse(p):p;}
 for(const row of candidates){
  const outputs=new Map();let witness=null,checked=0;
  outer:for(let j=0;j<Math.min(limit,sample.inputs.length);j++){
   const x=sample.inputs[j];let y=x,b=powSparse(x,row)^powSparse(x^1,row),bestB=2**n,bestX=0,extra=null;
   for(let k=0;k<n;k++){const p=y&~1;if(b<bestB){bestB=b;bestX=p;extra=null;}else if(b===bestB&&p!==bestX){if(extra===null)extra=[p];else if(!extra.includes(p))extra.push(p);}y=square(y);b=square(b);}
   checked++;
   for(const p of(extra?[bestX,...extra]:[bestX])){const old=outputs.get(bestB);if(!old)outputs.set(bestB,[p]);else if(!old.includes(p)){if(old.length===2){witness={output:bestB,pair_representatives:[old[0],old[1],p],sample_index:j,input_sample:x};break outer;}old.push(p);}}
  }
  rows.push({...row,result:witness?"REJECT_AT_LEAST_SIX":"PARTIAL_SURVIVOR",sample_orbits_tested:checked,sample_limit:limit,output_orbits_seen:outputs.size,witness});
 }
 return rows;
}

function independentlyVerifySparse26(field,rows) {
 const {m,q,primitive_polynomial:poly}=field,mask=q-1,M=q*q-1;
 function mul13(a,b){let r=0;while(b){if(b&1)r^=a;b>>>=1;a<<=1;if(a&q)a^=poly;}return r;}
 function pow13(x,e){let r=1;while(e){if(e&1)r=mul13(r,x);e=Math.floor(e/2);x=mul13(x,x);}return r;}
 function mul26(x,y){const a=x&mask,b=x>>>m,c=y&mask,d=y>>>m,ac=mul13(a,c),bd=mul13(b,d);return(ac^bd)|((mul13(a^b,c^d)^ac)<<m);}
 function pow26(x,e){let r=1;while(e){if(e&1)r=mul26(r,x);e=Math.floor(e/2);x=mul26(x,x);}return r;}
 function modPoly(a,b){while(a&&31-Math.clz32(a)>=31-Math.clz32(b))a^=b<<((31-Math.clz32(a))-(31-Math.clz32(b)));return a;}
 function gcdPoly(a,b){while(b){[a,b]=[b,modPoly(a,b)];}return a;}
 function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
 if(m!==13||q!==8192||poly!==8219)throw Error("wrong field");
 function primeDivisors(a){const r=[];for(let p=2;p*p<=a;p++)if(a%p===0){r.push(p);while(a%p===0)a/=p;}if(a>1)r.push(a);return r;}
 if(pow13(2,q)!==2)throw Error("Rabin final check failed");
 for(const p of primeDivisors(m))if(gcdPoly(pow13(2,2**(m/p))^2,poly)!==1)throw Error("Rabin proper factor");
 if(pow13(2,q-1)!==1)throw Error("generator final check failed");
 for(const p of primeDivisors(q-1))if(pow13(2,(q-1)/p)===1)throw Error("nonprimitive generator");
 const u=q;if((mul26(u,u)^u^1)!==0||pow26(u,q)!==(u^1))throw Error("extension failed");
 let count=0;
 for(const row of rows){
  const {exponent:d,sign,bits,witness:w}=row;if(!w)continue;
  const s=bits.reduce((a,k)=>a+2**k,0);if(d!==(sign<0?M-s:s)||gcd(d,M)!==1)throw Error("bad exponent");
  const xs=w.pair_representatives,six=new Set(xs.flatMap(x=>[x,x^1]));
  if(xs.length!==3||six.size!==6||[...six].some(x=>x<0||x>=q*q))throw Error("bad inputs");
  for(const x of xs)if((pow26(x,d)^pow26(x^1,d))!==w.output)throw Error("bad witness d="+d);
  count++;
 }
 return {verified:true,method:"Independent carryless GF(2^13) multiplication and generic quadratic-extension binary exponentiation, without logarithm tables or sparse exponentiation.",irreducibility_and_extension_checks_passed:true,rejected_exponents:count,full_exponent_power_evaluations:6*count,lean_verified:false};
}

function sparse26Bundle(field,screen,filter,sample,inventory,rows,verification){
 return {schema_version:1,target:"oeis-a401119",target_statement:{"repository":"lefttosolve2/open-math-agents","commit":"1628738516e1604b29f22905af0a2a9a092fb75c","path":"statements/oeis-a401119.lean","blob":"31bd532a378d07d1900cf213d0fac125832db78f"},scope:"An exact six-input rejection certificate for 27 n=26 sparse exponents remaining after prior screens; not a complete n=26 classification, not a proof or disproof of A401119, and not Lean verified.",claim:{"worker":"w23","canonical_claim":"1076309b8142fbd6a21a1f72cf51369b6ac4a579","generation":1},field_model:{"subfield_degree":13,"subfield_size":8192,"primitive_polynomial_integer":8219,"primitive_polynomial":"X^13 + X^4 + X^3 + X + 1","extension":"GF(2^13)[u]/(u^2+u+1)","encoding":"A+B*u is encoded as A | (B << 13); adding 1 toggles bit zero; subfield A uses polynomial basis modulo 8219."},prior_norm_certificate:{repository:"tharunekam/math-work",commit:"9786edbae635c4aad093e0ec3befca1d6bf066cc",path:"research/math-fleet/workers/w23/runs/20261204-a401119/experiments/norm26-results.json",blob:"1c97170acc21b59b72f3662d30ba6d18bce7d54f"},inventory,deterministic_sampling:sample.parameters,rows,independent_verification:verification,interpretation:"Every tested representative has differential uniformity at least six in the specified field model. Frobenius and inversion were used only for candidate selection; each of the 27 representative witnesses is verified directly. The omitted norm-family classes rely on the separately archived complete norm-family certificate."};
}

function runSparse26Weight4(){
 const {field,report:screen}=subfieldScreen(13);
 const filter=normSubfieldFilter(field,screen);
 const sample=normInputSample(field,65536);
 const inventory=sparse26Inventory(screen,filter);
 const rows=sparseCollisionBatch(field,sample,inventory.candidates,65536);
 const verification=independentlyVerifySparse26(field,rows);
 return sparse26Bundle(field,screen,filter,sample,inventory,rows,verification);
}

console.log(JSON.stringify(runSparse26Weight4(),null,2));
