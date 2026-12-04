// Reproducible, bounded mathematical exploration for the claimed oeis-a401119 task.

// Run with: node norm26-research.cjs > norm26-results.json

// No network, no filesystem mutation other than shell redirection, and no external dependencies.

// A rejection witness establishes at least six derivative solutions for its exact exponent.

// The retained standard cases are not DU4-certified here; this does not settle the full target.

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

function expandNormCertificates(field,screen,filter,collisions) {
  const {m,q,order}=field,exp=Uint16Array.from(field.exp),log=Int32Array.from(field.log);
  const byFilter=new Map(filter.rows.map(x=>[x.i,x])),byCollision=new Map(collisions.map(x=>[x.i,x]));
  const known=new Set(filter.known_standard_norm_indices),records=[],counts={subfield:0,trace_zero_or_one:0,sampled_orbits:0};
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
      stage=2;counts.sampled_orbits++;witness=c.witness;sampleIndex=c.witness.sample_index;inputSample=c.witness.input_sample;
    }
    records.push([i,i*(q+1)+1,stage,witness.output,...witness.pair_representatives,sampleIndex,inputSample]);
  }
  return {columns:["i","exponent_d","stage_0_subfield_1_trace01_2_sample","output_b","x1","x2","x3","sample_index_or_minus1","input_sample_or_minus1"],counts,records};
}

function independentlyVerifyNormCertificates(field,filter,certificate) {
  const {m,q,primitive_polynomial:poly}=field,mask=q-1,M=q*q-1,n=2*m;
  function mul13(a,b){let r=0;while(b){if(b&1)r^=a;b>>>=1;a<<=1;if(a&q)a^=poly;}return r;}
  function pow13(x,e){let r=1;while(e){if(e&1)r=mul13(r,x);e=Math.floor(e/2);x=mul13(x,x);}return r;}
  function mul26(x,y){const a=x&mask,b=x>>>m,c=y&mask,d=y>>>m,ac=mul13(a,c),bd=mul13(b,d),cross=mul13(a^b,c^d);return (ac^bd)|((cross^ac)<<m);}
  function pow26(x,e){let r=1;while(e){if(e&1)r=mul26(r,x);e=Math.floor(e/2);x=mul26(x,x);}return r;}
  function modPoly(a,b){while(a&&31-Math.clz32(a)>=31-Math.clz32(b))a^=b<<((31-Math.clz32(a))-(31-Math.clz32(b)));return a;}
  function gcdPoly(a,b){while(b){[a,b]=[b,modPoly(a,b)]}return a;}
  function primeDivisors(a){const r=[];for(let p=2;p*p<=a;p++)if(a%p===0){r.push(p);while(a%p===0)a/=p;}if(a>1)r.push(a);return r;}
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
  if(pow13(2,q)!==2)throw Error("Rabin final failed");
  for(const p of primeDivisors(m))if(gcdPoly(pow13(2,2**(m/p))^2,poly)!==1)throw Error("Rabin proper factor");
  if(pow13(2,q-1)!==1)throw Error("generator order failed");
  for(const p of primeDivisors(q-1))if(pow13(2,(q-1)/p)===1)throw Error("nonprimitive generator");
  const u=q;
  if((mul26(u,u)^u^1)!==0||pow26(u,q)!==(u^1))throw Error("extension relation failed");
  let trace1=0,term=1;for(let j=0;j<m;j++){trace1^=term;term=mul13(term,term);}if(trace1!==1)throw Error("extension trace failed");
  const seen=new Set(),known=new Set(filter.known_standard_norm_indices);
  for(const row of certificate.records){
    const [i,d,stage,b,x1,x2,x3]=row;
    if(seen.has(i)||known.has(i)||d!==i*(q+1)+1||gcd(d,M)!==1)throw Error("bad certificate index "+i);
    seen.add(i);const six=new Set([x1,x1^1,x2,x2^1,x3,x3^1]);
    if(six.size!==6||[...six].some(x=>x<0||x>=q*q)||b<0||b>=q*q)throw Error("bad distinct points "+i);
    for(const x of [x1,x2,x3])if((pow26(x,d)^pow26(x^1,d))!==b)throw Error("witness verification failed i="+i);
  }
  let eligible=0;
  for(let i=0;i<q-1;i++)if(gcd(i*(q+1)+1,M)===1){eligible++;if(!known.has(i)&&!seen.has(i))throw Error("missing eligible i="+i);}
  if(seen.size+known.size!==eligible)throw Error("coverage mismatch");
  return {verified:true,verification_method:"Independent carryless polynomial multiplication in GF(2^13), generic quadratic-extension multiplication, ordinary binary exponentiation by each full exponent d; no discrete-log tables, no norm-exponent shortcut.",subfield_irreducibility:"Rabin checks passed",subfield_generator:"full-order checks passed",extension:"u^2+u+1; absolute trace(1)=1; u^q=u+1 checked",eligible_norm_exponents:eligible,distinct_rejected_exponents:seen.size,distinct_inputs_per_witness:6,full_exponent_power_evaluations:seen.size*6,known_standard_norm_indices:[...known].sort((a,b)=>a-b),known_standard_uniformity_was_computationally_verified:false,lean_verified:false};
}

function norm26Bundle(field,screen,filter,sample,collisions,certificate,verification) {
  return {
    schema_version:1,
    target:"oeis-a401119",
    target_statement:{repository:"lefttosolve2/open-math-agents",commit:"1628738516e1604b29f22905af0a2a9a092fb75c",path:"statements/oeis-a401119.lean",blob:"31bd532a378d07d1900cf213d0fac125832db78f"},
    scope:"Exclusion certificate for the norm-scaling subfamily d=i*(2^13+1)+1 over GF(2^26). This is not the full n=26 classification, not a proof or disproof of OEIS A401119, and not a Lean checker receipt.",
    claim:{worker:"w23",canonical_claim:"1076309b8142fbd6a21a1f72cf51369b6ac4a579",generation:1},
    field_model:{subfield_degree:13,subfield_size:8192,primitive_polynomial_integer:8219,primitive_polynomial:"X^13 + X^4 + X^3 + X + 1",extension:"GF(2^13)[u]/(u^2+u+1)",encoding:"A+B*u is encoded as A | (B << 13); adding 1 toggles bit zero; subfield A uses polynomial basis modulo 8219."},
    family:{dimension:26,exponent_formula:"d=i*8193+1",i_min:0,i_max:8190,excluded_nonunit_indices:[4095],unit_exponents:8190,known_standard_norm_indices:filter.known_standard_norm_indices,known_standard_full_family_orbits:filter.standard_orbits,known_standard_full_family_orbit_count:filter.standard_orbits.length,known_standard_count_is_arithmetic_only:true,known_standard_uniformity_basis:"Published family theorems; no Lean proof or independent DU4 computation was performed for the three retained norm indices."},
    subfield_screen:screen,
    norm_subfield_filter:filter,
    deterministic_sampling:{parameters:sample.parameters,results:collisions},
    explicit_certificates:certificate,
    independent_verification:verification
  };
}

function runNorm26() {
  const base=subfieldScreen(13);
  const filter=normSubfieldFilter(base.field,base.report);
  const sample=normInputSample(base.field,65536);
  const indices=filter.rows.filter(x=>!x.witness&&!x.known_standard_family).map(x=>x.i);
  const collisions=normCollisionBatch(base.field,filter,sample,indices,0,indices.length,65536);
  const certificates=expandNormCertificates(base.field,base.report,filter,collisions);
  const verification=independentlyVerifyNormCertificates(base.field,filter,certificates);
  return norm26Bundle(base.field,base.report,filter,sample,collisions,certificates,verification);
}

const norm26Result = runNorm26();

if (typeof process !== 'undefined' && process.stdout) process.stdout.write(JSON.stringify(norm26Result) + '\n');

else globalThis.norm26Result = norm26Result;

