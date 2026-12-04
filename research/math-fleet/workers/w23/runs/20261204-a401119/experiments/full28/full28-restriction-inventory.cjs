// Reproduce: node full28-restriction-inventory.cjs OUTPUT_DIRECTORY
// Allocates only proper-subfield tables; it does not search GF(2^28).
"use strict";
const fs=require("node:fs"),path=require("node:path");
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
function full28SubfieldProof(field,screen){
 const {m,q,order,primitive_polynomial:poly}=field,exp=Uint16Array.from(field.exp),log=Int32Array.from(field.log),pass=new Set(screen.passes.flatMap(r=>r.members)),rows=[];
 function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
 function mul(a,b){let z=0;while(b){if(b&1)z^=a;b>>>=1;a<<=1;if(a&q)a^=poly;}return z;}
 function pow(a,e){let z=1;while(e){if(e&1)z=mul(z,a);e=Math.floor(e/2);a=mul(a,a);}return z;}
 function rem(x,y){while(x&&31-Math.clz32(x)>=31-Math.clz32(y))x^=y<<((31-Math.clz32(x))-(31-Math.clz32(y)));return x;}
 function pgcd(a,b){while(b){[a,b]=[b,rem(a,b)];}return a;}
 function primes(a){const ps=[];for(let p=2;p*p<=a;p++)if(a%p===0){ps.push(p);while(a%p===0)a/=p;}if(a>1)ps.push(a);return ps;}
 if(pow(2,q)!==2)throw Error("Rabin final");for(const p of primes(m))if(pgcd(pow(2,2**(m/p))^2,poly)!==1)throw Error("Rabin factor");
 for(const p of primes(order))if(pow(2,order/p)===1)throw Error("generator order");
 const counts=new Uint8Array(q),first=new Uint16Array(q),second=new Uint16Array(q);
 for(let d=1;d<order;d++)if(gcd(d,order)===1&&!pass.has(d)){
  counts.fill(0);let w=null;
  for(let x=0;x<q;x+=2){
   const a=x?exp[log[x]*d%order]:0,b=exp[log[x^1]*d%order],c=a^b;
   if(counts[c]===0)first[c]=x;else if(counts[c]===1)second[c]=x;
   if(++counts[c]===3){w=[d,c,first[c],second[c],x];break;}
  }
  if(!w)throw Error("missing rejection d="+d);
  const [,b,x,y,z]=w;
  if(new Set([x,x^1,y,y^1,z,z^1]).size!==6||[x,y,z].some(t=>(pow(t,d)^pow(t^1,d))!==b))throw Error("false field witness");
  rows.push(w);
 }
 if(rows.length+pass.size!==screen.eligible_exponents)throw Error("incomplete subfield");
 return {m,field_size:q,primitive_polynomial:poly,unit_exponents:screen.eligible_exponents,classes_mod_frobenius_and_inverse:screen.classes_tested,pass_classes:screen.passes,pass_exponents:pass.size,rejected_exponents:rows.length,rows_columns:["d","b","x1","x2","x3"],six_input_witnesses:rows,full_powers_in_independent_carryless_replay:6*rows.length};
}
function full28Inventory(s14,s4){
 const n=28,q=16384,M=2**n-1,F=[3,5,29,43,113,127],A=q-1,B=q+1,phi=F.reduce((v,p)=>v*(p-1),1);
 function frob(d){let b=d,x=d;for(let k=1;k<n;k++){x=(2*x)%M;if(x<b)b=x;}return b;}
 function inv(a){let t=0,u=1,r=M,s=a;while(s){const k=Math.floor(r/s);[t,u]=[u,t-k*u];[r,s]=[s,r-k*s];}if(r!==1)throw Error("not unit");return(t%M+M)%M;}
 const sub14=new Set(s14.passes.flatMap(r=>r.members)),sub4=new Set(s4.passes.flatMap(r=>r.members));
 const bl=2**14+2**7+1,known=new Set([frob(bl),frob(inv(bl)),frob(M-1)]);
 const retained=[];let units14=0,unitsBoth=0,frobBoth=0,self=0;
 for(const residue of sub14)for(let k=0;k<B;k++){
  const d=residue+k*A;if(d%5===0||d%29===0||d%113===0)continue;units14++;
  if(!sub4.has(d%15))continue;unitsBoth++;
  if(frob(d)!==d)continue;frobBoth++;const j=frob(inv(d));if(j<d)continue;
  if(j===d)self++;retained.push({representative:d,inverse_representative:j,unit_exponents:d===j?n:2*n,standard:known.has(d)||known.has(j)});
 }
 retained.sort((a,b)=>a.representative-b.representative);
 if(known.size!==3||retained.reduce((s,r)=>s+r.unit_exponents,0)!==unitsBoth)throw Error("orbit coverage");
 const standardRows=retained.filter(r=>r.standard),residual=retained.filter(r=>!r.standard).map(r=>r.representative);
 const totalFrob=phi/n;
 // A Frobenius orbit is inversion-fixed iff d^2 is a power of two mod M.
 // CRT on 6 distinct odd primes: each even k gives 64 square roots of 2^k;
 // odd k gives none modulo 3. Each of the 28 residues 2^k is distinct.
 const unfilteredFixed=((n/2)*(2**F.length))/n,ungrouped=(totalFrob+unfilteredFixed)/2;
 return {n,field_size:M+1,modulus:M,factorization:F,all_unit_exponents:phi,all_unit_frobenius_orbits:totalFrob,all_unit_inversion_fixed_frobenius_orbits:unfilteredFixed,all_unit_frobenius_inverse_classes:ungrouped,subfield14_pass_unit_exponents:sub14.size,subfield4_pass_unit_exponents:sub4.size,units_passing_subfield14:units14,units_passing_both_subfields:unitsBoth,after_restrictions_frobenius_orbits:frobBoth,after_restrictions_inversion_fixed_frobenius_orbits:self,after_restrictions_frobenius_inverse_classes:retained.length,known_positive_reps_arithmetic_only:[...known].sort((a,b)=>a-b),known_positive_frobenius_inverse_classes:standardRows,remaining_classes:residual.length,remaining_representatives:residual};
}
const out=process.argv[2];if(!out)throw Error("expected output directory");
const a=subfieldScreen(14),b=subfieldScreen(4);
const proof14=full28SubfieldProof(a.field,a.report),proof4=full28SubfieldProof(b.field,b.report);
const inv=full28Inventory(a.report,b.report),ds=inv.remaining_representatives;delete inv.remaining_representatives;
const result={schema_version:1,target:"oeis-a401119",scope:"Proper-subfield negative certificates and arithmetic n=28 inventory only; no GF(2^28) search, no DU4 certificate for the remaining list, and no Lean checker run.",inventory:inv,subfield14:proof14,subfield4:proof4};
fs.writeFileSync(path.join(out,"full28-restriction-results.json"),JSON.stringify(result)+"\n");
fs.writeFileSync(path.join(out,"full28-residual-candidates.txt"),ds.join("\n")+"\n");
