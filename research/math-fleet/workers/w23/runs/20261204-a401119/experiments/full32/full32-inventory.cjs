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
function slopeInventory32(sub){
 const q=65536,A=q-1,B=q+1,M=q*q-1,pass=new Set(sub.pass_classes.flatMap(r=>r.members));
 function inv(s){let t=0,u=1,r=B,v=s;while(v){const h=Math.floor(r/v);[t,u]=[u,t-h*u];[r,v]=[v,r-h*v];}if(r!==1)throw Error("nonunit slope");return(t%B+B)%B;}
 function normD(s){const t=((s-1)*32769)%B;return (t?t:B)*A-1;}
 function frobMin(e){let d=e,b=e;for(let j=1;j<32;j++){d=d*2%M;b=Math.min(b,d);}return b;}
 const inverseRot=new Set();let h=A-1;for(let k=0;k<16;k++){inverseRot.add(h);h=2*h%A;}if(pass.size!==16||[...pass].some(v=>!inverseRot.has(v)))throw Error("proper subfield conclusion mismatch");
 const seen=new Set(),classes=[],frobs=new Set();let raw=0;
 for(let s=1;s<B;s++){
  if(seen.has(s))continue;
  const iv=inv(s),group=[...new Set([s,B-s,iv,B-iv])].sort((a,b)=>a-b);
  const ds=group.map(normD),reps=[...new Set(ds.map(frobMin))].sort((a,b)=>a-b);
  for(const k of group){if(seen.has(k))throw Error("slope overlap");seen.add(k);}
  for(const f of reps){if(frobs.has(f))throw Error("orbit overlap");frobs.add(f);}
  for(let i=0;i<ds.length;i++)if(ds[i]%A!==A-1||ds[i]%B!==(B-group[i])%B)throw Error("CRT consistency error");
  const members=group.length*16;raw+=members;
  classes.push({s:group[0],equivalent_slopes:group,normalized_exponent:normD(group[0]),frobenius_representatives:reps,raw_unit_exponents:members,known_inverse:group[0]===1});
 }
 if(seen.size!==65536||raw!==1048576||frobs.size!==32768||classes.length!==16385)throw Error("coverage mismatch");
 return {n:32,m:16,q,A,B,M,subfield_modulus:65581,all_unit_exponents:2147483648,subfield_disallowed_residues:32752,all_unit_exponents_excluded_by_subfield:2147483648-raw,retained_raw_unit_exponents:raw,retained_frobenius_orbits:frobs.size,retained_frobenius_inverse_classes:classes.length,normalized_two_element_slope_classes:classes.filter(c=>c.equivalent_slopes.length===2),known_inverse_frobenius_orbits:1,residual_slope_classes:classes.length-1,classes};
}
function serialize32(inv,proof){
 const summary={...inv};delete summary.classes;
 const tsv="s\tnormalized_exponent\tfrobenius_representatives\tequivalent_slopes\n"+inv.classes.filter(r=>!r.known_inverse).map(r=>[r.s,r.normalized_exponent,r.frobenius_representatives.join(","),r.equivalent_slopes.join(",")].join("\t")).join("\n")+"\n";
 return {summary:JSON.stringify({schema_version:1,target:"oeis-a401119",scope:"Arithmetic/necessary proper-subfield restriction only. No n=32 candidate has been classified by these artifacts.",inventory:summary},null,2)+"\n",proof:JSON.stringify(proof)+"\n",slopes:tsv};
}
const dir=process.argv[2];if(!dir)throw Error("usage: node full32-inventory.cjs OUTPUT_DIRECTORY");
const r=subfieldScreen(16),proof=full28SubfieldProof(r.field,r.report),v=serialize32(slopeInventory32(proof),proof);
for(const [f,k]of[["full32-inventory.json","summary"],["full32-restriction16.json","proof"],["full32-slopes.tsv","slopes"]])fs.writeFileSync(path.join(dir,f),v[k]);
