// Explicit field-model bridge for the A401119 n=26 finite computation.
// node full26-field-bridge.cjs norm26-results.json sparse26-weight4-results.json
// Verifies archived six-input witnesses in the same polynomial basis as full26-probe.
"use strict";
const fs=require("node:fs"),crypto=require("node:crypto");
function gitBlob(x){return crypto.createHash("sha1").update("blob "+x.length+"\0").update(x).digest("hex");}
function read(f,h){const b=fs.readFileSync(f);if(gitBlob(b)!==h)throw Error("wrong input blob "+f);return JSON.parse(b);}
const a=read(process.argv[2],"1c97170acc21b59b72f3662d30ba6d18bce7d54f"),s=read(process.argv[3],"cebef296289efabb2b1f664e34384c0feb7dcd53");
const n=26,m=13,N=2**n,M=N-1,q=2**m,P=67108935,S=8219;
function requireFact(ok,msg){if(!ok)throw Error(msg);}
function mul(x,y){let z=0;while(y){if(y&1)z^=x;y>>>=1;x<<=1;if(x&N)x^=P;}return z;}
function pow(x,e){let r=1;while(e){if(e%2)r=mul(r,x);e=Math.floor(e/2);x=mul(x,x);}return r;}
function polyRem(x,y){while(x&&31-Math.clz32(x)>=31-Math.clz32(y))x^=y<<((31-Math.clz32(x))-(31-Math.clz32(y)));return x;}
function polyGcd(x,y){while(y){[x,y]=[y,polyRem(x,y)];}return x;}
function peval(poly,x){let r=0;for(let k=31-Math.clz32(poly);k>=0;k--)r=mul(r,x)^((poly>>>k)&1);return r;}
requireFact(pow(2,N)===2,"Rabin final");
for(const p of[2,13])requireFact(polyGcd(pow(2,2**(n/p))^2,P)===1,"Rabin proper factor");
for(const p of[3,2731,8191])requireFact(pow(2,M/p)!==1,"primitive order");
const g=pow(2,q+1);requireFact(pow(g,q-1)===1&&g!==1,"bad subfield generator");
let z=g,j=1;for(;j<q-1;j++,z=mul(z,g))if(peval(S,z)===0)break;
requireFact(j<q-1&&pow(z,q)===z,"missing GF13 embedding root");
const u=pow(2,M/3);requireFact((mul(u,u)^u^1)===0&&pow(u,q)===(u^1),"bad quadratic root");
const v=Array(q),vu=Array(q);for(let x=0;x<q;x++){v[x]=peval(x,z);vu[x]=mul(v[x],u);}
requireFact(new Set(v).size===q,"subfield noninjective");
function phi(x){return v[x&(q-1)]^vu[x>>>m];}
const basis=[];for(let k=0;k<n;k++)basis.push(phi(2**k));
const piv=Array(n).fill(0);let rank=0;for(let x of basis){for(let k=n-1;k>=0;k--)if(x&(2**k)){if(piv[k])x^=piv[k];else{piv[k]=x;rank++;break;}}}
requireFact(rank===n&&phi(0)===0&&phi(1)===1,"not a unital additive bijection");
// The source presentation has precisely p(z)=0 and u^2+u+1=0 as its
// polynomial relations. These checked relations and rank26 give a field
// isomorphism. We additionally replay every negative witness at its full d.
const digest=crypto.createHash("sha256");let full=0;
function check(d,b,xs,label){
 const y=phi(b),ps=xs.map(phi),six=ps.flatMap(x=>[x,x^1]);requireFact(new Set(six).size===6,"nondistinct "+label);
 for(const x of ps)requireFact((pow(x,d)^pow(x^1,d))===y,"witness mismatch "+label);
 digest.update(JSON.stringify([label,d,y,...ps])+"\n");full+=6;
}
const bad=new Set(),normIndices=new Set(),stages={};
for(const [i,d,stage,b,x,y,z] of a.explicit_certificates.records){
 requireFact(!normIndices.has(i)&&d===i*(q+1)+1,"broken norm index");normIndices.add(i);
 check(d,b,[x,y,z],"norm:"+i);stages[stage]=(stages[stage]||0)+1;
 if(stage===0){
  requireFact([x,y,z,b].every(t=>0<=t&&t<q),"outside embedded subfield");
  const h=(2*i+1)%(q-1);requireFact(!bad.has(h),"duplicate bad residue");
  check(h,b,[x,y,z],"subfield:"+h);bad.add(h);
 }
}
const pass=new Set(a.subfield_screen.passes.flatMap(p=>p.members));
for(let h=1;h<q-1;h++)requireFact(bad.has(h)!==pass.has(h),"restriction partition");
requireFact(bad.size===7813&&pass.size===377&&normIndices.size===8187,"wrong norm/restriction coverage");
const sparse=new Set();for(const r of s.rows){requireFact(!sparse.has(r.exponent)&&r.witness,"duplicate/missing sparse witness");sparse.add(r.exponent);check(r.exponent,r.witness.output,r.witness.pair_representatives,"sparse:"+r.exponent);}
requireFact(sparse.size===27,"sparse coverage");
console.log(JSON.stringify({schema_version:1,target:"oeis-a401119",target_dimension:26,source_model:"GF(2^13)[u]/(u^2+u+1), GF(2^13) modulus8219, packed A|(B<<13)",target_model_polynomial:P,target_generator:2,subfield_generator:g,source_base_generator_image:z,subfield_root_exponent_of_g:j,source_quadratic_generator_image:u,images_of_26_binary_basis_vectors:basis,embedding_binary_rank:rank,norm26_witnesses_replayed:normIndices.size,stage_counts:stages,restriction_witnesses_additionally_replayed_at_their_actual_GF13_exponent:bad.size,other_restriction_residues:pass.size,sparse26_witnesses_replayed:sparse.size,full_power_evaluations:full,transported_witness_stream_sha256:digest.digest("hex"),note:"Finite arithmetic only; this bridges the explicit computational fields, not the canonical Lean GaloisField definition."},null,2));
