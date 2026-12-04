// OEIS A401119 bounded n=30 norm-scaling family research certificate.
// Reproduce: node norm30-research.cjs > norm30-results.json
// No packages or network required. Deterministic, all explicit witnesses.
// Exact full-power verification covers all 26,997 nonstandard unit indices.
// The three retained known-family indices are not DU4-certified by this code.
// This is not a Lean checker receipt or an all-exponent classification.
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
  return {field:{m,q,order,primitive_polynomial:F.poly,primitive_polynomial_hex:"0x"+F.poly.toString(16),exp:Array.from(F.exp),log:Array.from(F.log),square:Array.from(F.square)},report:{scope:"Complete ordinary differential-uniformity-at-most-four screen of permutation powers in GF(2^"+m+"), grouped by Frobenius and modular inversion. Untrusted computation, not a Lean certificate.",m,primitive_polynomial:F.poly,eligible_exponents:eligible,covered_exponents:covered,classes_tested:rows.length,passes,rows}};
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
  return {scope:"n="+n+" norm-scaling exponents d=i(2^"+m+"+1)+1. Exact derivative scan for relative trace B=0 or1 only; survivors are not certified DU4.",m,n,extension_polynomial:"u^2+u+1",absolute_trace_of_one:m%2,subfield_primitive_polynomial:field.primitive_polynomial,candidate_count:indices.length,known_standard_norm_indices:[...normIndices].sort((a,b)=>a-b),standard_orbits:[...standardOrbits].sort((a,b)=>a[0]-b[0]).map(([representative,members])=>({representative,members})),rows};
}

function normProperSubfieldFilter(field,screen,smallFields){
 const {m,q,order}=field,mask=q-1,exp=Uint16Array.from(field.exp),log=Int32Array.from(field.log);
 function mul(a,b){return a&&b?exp[log[a]+log[b]]:0;}
 function evalPoly(poly,x){let y=0;for(let k=31-Math.clz32(poly);k>=0;k--)y=mul(y,x)^((poly>>>k)&1);return y;}
 function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
 const smallReports=[];
 for(const F of smallFields){
  const k=F.m,s=F.q,ord=F.order,se=Uint16Array.from(F.exp),sl=Int32Array.from(F.log),ss=Uint16Array.from(F.square),smask=s-1;
  if(m%k||k%2!==1||m%2!==1)throw Error("incompatible subfield");
  function smul(a,b){return a&&b?se[sl[a]+sl[b]]:0;}
  let root=null;
  for(let j=1;j<ord;j++){const t=exp[(order/ord)*j];if(evalPoly(F.primitive_polynomial,t)===0){root=t;break;}}
  if(root===null)throw Error("no embedding");
  const embed=Array(s);
  for(let a=0;a<s;a++)embed[a]=evalPoly(a,root);
  const rows=[];
  for(let i=0;i<ord;i++){
   if(gcd(2*i+1,ord)!==1)continue;
   const powers=new Uint16Array(s);for(let a=1;a<s;a++)powers[a]=se[(sl[a]*i)%ord];
   const counts=new Uint16Array(s*s),first=new Uint32Array(s*s),second=new Uint32Array(s*s);
   let witness=null,maxPairs=0,tested=0;
   for(let x=0;x<s*s;x+=2){
    const A=x&smask,B=x>>>k,v=ss[A]^smul(A,B)^ss[B],w=v^B^1,t=powers[v]^powers[w];
    const b=(smul(A,t)^powers[w])|(smul(B,t)<<k);tested++;
    if(counts[b]===0)first[b]=x;if(counts[b]===1)second[b]=x;counts[b]++;maxPairs=Math.max(maxPairs,counts[b]);
    if(counts[b]===3&&!witness)witness={output:b,pair_representatives:[first[b],second[b],x]};
   }
   rows.push({i,exponent:i*(s+1)+1,differential_uniformity:2*maxPairs,pairs_tested:tested,witness});
  }
  smallReports.push({m:k,n:2*k,poly:F.primitive_polynomial,embedding_root:root,embedding:embed,rows});
 }
 const rows=[];
 for(const row of screen.rows){
  if(row.known_standard_family||row.witness)continue;
  let rejection=null;
  for(const small of smallReports){
   const idx=row.i%(2**small.m-1),r=small.rows.find(r=>r.i===idx);
   if(!r)throw Error("missing unit restriction");
   if(r.witness){
    const smask=2**small.m-1;
    function emb(x){return small.embedding[x&smask]|(small.embedding[x>>>small.m]<<m);}
    rejection={...row,result:"REJECT_AT_LEAST_SIX",stage:"proper_even_subfield",proper_subfield_dimension:small.n,proper_subfield_i:idx,witness:{output:emb(r.witness.output),pair_representatives:r.witness.pair_representatives.map(emb),sample_index:-1,input_sample:-1}};break;
   }
  }
  rows.push(rejection||{...row,result:"PARTIAL_SURVIVOR",stage:"unresolved_after_proper_subfields"});
 }
 return {scope:"Proper even subfields GF(2^6) and GF(2^10) inside GF(2^30), for the norm-scaling family only.",small_fields:smallReports,rows};
}

function norm30InverseGroups(field,proper){
 const {order}=field;
 function inverse(a,M){let t=0,u=1,r=M,s=a;while(s){const k=Math.floor(r/s);[t,u]=[u,t-k*u];[r,s]=[s,r-k*s];}if(r!==1)throw Error("nonunit");return(t%M+M)%M;}
 const indices=proper.rows.filter(r=>!r.witness).map(r=>r.i),set=new Set(indices),groups=[];
 for(const i of indices){const j=((order-i)*inverse((2*i+1)%order,order))%order;if(!set.has(j))throw Error("missing inverse partner");if(i<=j)groups.push({i,j});}
 return groups;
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

function normCollisionBatch(field,filter,sample,indices,start,count,limit) {
  const {m,q,order}=field,n=2*m,exp=Uint16Array.from(field.exp),log=Int32Array.from(field.log),sq=Uint16Array.from(field.square),mask=q-1,rows=[];
  function mul(a,b){return a&&b?exp[log[a]+log[b]]:0;}
  for(let z=start;z<Math.min(indices.length,start+count);z++){
    const i=indices[z],powers=new Uint16Array(q);
    for(let a=1;a<q;a++)powers[a]=exp[(log[a]*i)%order];
    const outputs=new Map();
    let witness=null,checked=0;
    outer:for(let j=0;j<Math.min(limit,sample.inputs.length);j++){
      const x=sample.inputs[j],A=x&mask,B=x>>>m,v=sq[A]^mul(A,B)^sq[B],w=v^B^1,s=powers[v]^powers[w];
      let xa=A,xb=B,ba=mul(A,s)^powers[w],bb=mul(B,s);
      let bestB=2**n,bestX=0,extra=null;
      for(let k=0;k<n;k++){
        const b=ba|(bb<<m),p=(xa|(xb<<m))&~1;
        if(b<bestB){bestB=b;bestX=p;extra=null;}
        else if(b===bestB&&p!==bestX){if(extra===null)extra=[p];else if(!extra.includes(p))extra.push(p);}
        const sxb=sq[xb],sbb=sq[bb];xa=sq[xa]^sxb;xb=sxb;ba=sq[ba]^sbb;bb=sbb;
      }
      checked++;
      const aligned=extra?[bestX,...extra]:[bestX];
      for(const p of aligned){
        const old=outputs.get(bestB);
        if(!old)outputs.set(bestB,[p]);
        else if(!old.includes(p)){
          if(old.length===2){witness={output:bestB,pair_representatives:[old[0],old[1],p],sample_index:j,input_sample:x};break outer;}
          old.push(p);
        }
      }
    }
    rows.push({i,exponent:i*(q+1)+1,result:witness?"REJECT_AT_LEAST_SIX":"PARTIAL_SURVIVOR",sample_orbits_tested:checked,sample_limit:limit,output_orbits_seen:outputs.size,witness});
  }
  return rows;
}

function norm30CompleteCollisions(field,proper,representatives,groups) {
 const {m,q,order}=field,mask=q-1,M=q*q-1,exp=Uint16Array.from(field.exp),log=Int32Array.from(field.log);
 function mul15(a,b){return a&&b?exp[log[a]+log[b]]:0;}
 function mul(x,y){const a=x&mask,b=x>>>m,c=y&mask,d=y>>>m,ac=mul15(a,c),bd=mul15(b,d);return(ac^bd)|((mul15(a^b,c^d)^ac)<<m);}
 function pow(x,e){let r=1;while(e){if(e&1)r=mul(r,x);e=Math.floor(e/2);x=mul(x,x);}return r;}
 const byRep=new Map(representatives.map(r=>[r.i,r])),rows=proper.rows.filter(r=>r.witness).map(r=>({...r}));
 for(const g of groups){
  const r=byRep.get(g.i);if(!r?.witness)throw Error("missing representative");
  rows.push({...r,sample_limit:524288,stage:"sampled_orbits"});
  const d=r.exponent,e=g.j*(q+1)+1;
  if(BigInt(d)*BigInt(e)%BigInt(M)!==1n)throw Error("bad inverse exponent");
  const b=r.witness.output;if(b===0)throw Error("zero permutation differential");
  const ib=pow(b,M-1),xs=r.witness.pair_representatives.map(x=>mul(pow(x,d),ib)&~1),out=pow(ib,e);
  for(const x of xs)if((pow(x,e)^pow(x^1,e))!==out)throw Error("inverse witness failed");
  rows.push({i:g.j,exponent:e,result:"REJECT_AT_LEAST_SIX",stage:"inverse_transformed",source_i:g.i,witness:{output:out,pair_representatives:xs,sample_index:-1,input_sample:-1}});
 }
 rows.sort((a,b)=>a.i-b.i);
 return {inverse_witness_identity:"If F_d(x+1)+F_d(x)=b and de=1 mod(2^n-1), then y=F_d(x)/b satisfies F_e(y+1)+F_e(y)=b^(-e). Each transformed witness is directly verified again.",rows};
}

function expandNorm30Certificates(field,screen,filter,collisions) {
  const {m,q,order}=field,exp=Uint16Array.from(field.exp),log=Int32Array.from(field.log);
  const byFilter=new Map(filter.rows.map(x=>[x.i,x])),byCollision=new Map(collisions.map(x=>[x.i,x]));
  const known=new Set(filter.known_standard_norm_indices),records=[],counts={subfield:0,trace_zero_or_one:0,sampled_orbits:0,proper_even_subfield:0,inverse_transformed:0};
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
  for(let i=0;i<q-1;i++){
    const h=(2*i+1)%order;
    if(gcd(h,order)!==1||known.has(i))continue;
    let stage,witness,sampleIndex=-1,inputSample=-1;
    const f=byFilter.get(i);
    if(!f){
      stage=0;counts.subfield++;
      const counts0=new Uint8Array(q),first=new Uint16Array(q),second=new Uint16Array(q);
      for(let x=0;x<q;x+=2){
        const a=x===0?0:exp[(log[x]*h)%order],b=exp[(log[x^1]*h)%order],v=a^b;
        if(counts0[v]===0)first[v]=x;if(counts0[v]===1)second[v]=x;counts0[v]++;
        if(counts0[v]===3){witness={output:v,pair_representatives:[first[v],second[v],x]};break;}
      }
      if(!witness)throw Error("missing subfield rejection for i="+i);
    }else if(f.witness){stage=1;counts.trace_zero_or_one++;witness=f.witness;}
    else{
      const c=byCollision.get(i);if(!c?.witness)throw Error("unresolved i="+i);
      if(c.stage==="proper_even_subfield"){stage=3;counts.proper_even_subfield++;}else if(c.stage==="inverse_transformed"){stage=4;counts.inverse_transformed++;}else{stage=2;counts.sampled_orbits++;}witness=c.witness;sampleIndex=c.witness.sample_index;inputSample=c.witness.input_sample;
    }
    records.push([i,i*(q+1)+1,stage,witness.output,...witness.pair_representatives,sampleIndex,inputSample]);
  }
  return {columns:["i","exponent_d","stage_0_subfield_1_trace01_2_sample_3_proper_subfield_4_inverse","output_b","x1","x2","x3","sample_index_or_minus1","input_sample_or_minus1"],counts,records};
}

function independentlyVerifyNorm30Certificates(field,filter,certificate) {
  const {m,q,primitive_polynomial:poly}=field,mask=q-1,M=q*q-1,n=2*m;
  function mul15(a,b){let r=0;while(b){if(b&1)r^=a;b>>>=1;a<<=1;if(a&q)a^=poly;}return r;}
  function pow15(x,e){let r=1;while(e){if(e&1)r=mul15(r,x);e=Math.floor(e/2);x=mul15(x,x);}return r;}
  function mul30(x,y){const a=x&mask,b=x>>>m,c=y&mask,d=y>>>m,ac=mul15(a,c),bd=mul15(b,d),cross=mul15(a^b,c^d);return (ac^bd)|((cross^ac)<<m);}
  function pow30(x,e){let r=1;while(e){if(e&1)r=mul30(r,x);e=Math.floor(e/2);x=mul30(x,x);}return r;}
  function modPoly(a,b){while(a&&31-Math.clz32(a)>=31-Math.clz32(b))a^=b<<((31-Math.clz32(a))-(31-Math.clz32(b)));return a;}
  function gcdPoly(a,b){while(b){[a,b]=[b,modPoly(a,b)]}return a;}
  function primeDivisors(a){const r=[];for(let p=2;p*p<=a;p++)if(a%p===0){r.push(p);while(a%p===0)a/=p;}if(a>1)r.push(a);return r;}
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
  if(pow15(2,q)!==2)throw Error("Rabin final failed");
  for(const p of primeDivisors(m))if(gcdPoly(pow15(2,2**(m/p))^2,poly)!==1)throw Error("Rabin proper factor");
  if(pow15(2,q-1)!==1)throw Error("generator order failed");
  for(const p of primeDivisors(q-1))if(pow15(2,(q-1)/p)===1)throw Error("nonprimitive generator");
  const u=q;
  if((mul30(u,u)^u^1)!==0||pow30(u,q)!==(u^1))throw Error("extension relation failed");
  let trace1=0,term=1;for(let j=0;j<m;j++){trace1^=term;term=mul15(term,term);}if(trace1!==1)throw Error("extension trace failed");
  const seen=new Set(),known=new Set(filter.known_standard_norm_indices);
  for(const row of certificate.records){
    const [i,d,stage,b,x1,x2,x3]=row;
    if(seen.has(i)||known.has(i)||d!==i*(q+1)+1||gcd(d,M)!==1)throw Error("bad certificate index "+i);
    seen.add(i);const six=new Set([x1,x1^1,x2,x2^1,x3,x3^1]);
    if(six.size!==6||[...six].some(x=>x<0||x>=q*q)||b<0||b>=q*q)throw Error("bad distinct points "+i);
    for(const x of [x1,x2,x3])if((pow30(x,d)^pow30(x^1,d))!==b)throw Error("witness verification failed i="+i);
  }
  let eligible=0;
  for(let i=0;i<q-1;i++)if(gcd(i*(q+1)+1,M)===1){eligible++;if(!known.has(i)&&!seen.has(i))throw Error("missing eligible i="+i);}
  if(seen.size+known.size!==eligible)throw Error("coverage mismatch");
  return {verified:true,verification_method:"Independent carryless polynomial multiplication in GF(2^15), generic quadratic-extension multiplication, ordinary binary exponentiation by each full exponent d; no discrete-log tables, no norm-exponent shortcut.",subfield_irreducibility:"Rabin checks passed",subfield_generator:"full-order checks passed",extension:"u^2+u+1; absolute trace(1)=1; u^q=u+1 checked",eligible_norm_exponents:eligible,distinct_rejected_exponents:seen.size,distinct_inputs_per_witness:6,full_exponent_power_evaluations:seen.size*6,known_standard_norm_indices:[...known].sort((a,b)=>a-b),known_standard_uniformity_was_computationally_verified:false,lean_verified:false};
}

function norm30Bundle(field,screen,filter,proper,groups,sample,reps,complete,cert,verification){
 return {schema_version:1,target:"oeis-a401119",target_statement:{"repository":"lefttosolve2/open-math-agents","commit":"1628738516e1604b29f22905af0a2a9a092fb75c","path":"statements/oeis-a401119.lean","blob":"31bd532a378d07d1900cf213d0fac125832db78f"},claim:{"worker":"w23","canonical_claim":"1076309b8142fbd6a21a1f72cf51369b6ac4a579","generation":1},scope:"Complete negative certificate for nonstandard unit exponents in the n=30 norm-scaling family d=i*(2^15+1)+1. This does not classify arbitrary n=30 exponents, prove or disprove A401119, or constitute a Lean checker receipt.",field_model:{subfield_degree:15,subfield_size:32768,primitive_polynomial_integer:32771,primitive_polynomial:"X^15 + X + 1",extension:"GF(2^15)[u]/(u^2+u+1)",encoding:"A+B*u is encoded as A | (B << 15); adding 1 toggles bit zero; subfield A uses polynomial basis modulo32771."},family:{dimension:30,exponent_formula:"d=i*32769+1",i_min:0,i_max:32766,unit_condition:"gcd(2*i+1,32767)=1",unit_exponents:27000,known_standard_norm_indices:filter.known_standard_norm_indices,known_standard_full_family_orbits:filter.standard_orbits,known_standard_full_family_orbit_count:filter.standard_orbits.length,known_standard_count_is_arithmetic_only:true,known_standard_uniformity_basis:"Published Gold/inverse family results; the three retained indices were not independently certified DU4 by this experiment or by Lean."},subfield_screen:screen,norm_subfield_filter:filter,proper_even_subfields:proper,inverse_pair_inventory:groups,deterministic_sampling:{parameters:sample.parameters,representative_results:reps},complete_remaining_witnesses:complete,explicit_certificates:cert,independent_verification:verification};
}

function runNorm30(){
 const {field,report:screen}=subfieldScreen(15),filter=normSubfieldFilter(field,screen);
 const small=[subfieldScreen(3).field,subfieldScreen(5).field];
 const proper=normProperSubfieldFilter(field,filter,small),groups=norm30InverseGroups(field,proper);
 const sample=normInputSample(field,524288),indices=groups.map(g=>g.i);
 const reps=normCollisionBatch(field,filter,sample,indices,0,indices.length,524288);
 const complete=norm30CompleteCollisions(field,proper,reps,groups);
 const cert=expandNorm30Certificates(field,screen,filter,complete.rows);
 const verification=independentlyVerifyNorm30Certificates(field,filter,cert);
 return norm30Bundle(field,screen,filter,proper,groups,sample,reps,complete,cert,verification);
}

console.log(JSON.stringify(runNorm30(),null,2));
