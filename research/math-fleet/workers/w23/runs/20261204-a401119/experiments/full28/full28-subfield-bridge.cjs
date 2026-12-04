// Small explicit restriction embeddings for GF(2^28) tower evidence.
// node full28-subfield-bridge.cjs full28-restriction-results.json
"use strict";
const fs=require("node:fs"),crypto=require("node:crypto"),raw=fs.readFileSync(process.argv[2]);
if(crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex")!=="6cd28c31a726d4e4937c9afb95e9ba5968e36ba5")throw Error("restriction result pin");
const result=JSON.parse(raw),q=16384,A=q-1,N=q*q,M=N-1,poly=16427,eta=512,g=99383505;
function ck(ok,msg){if(!ok)throw Error(msg);}
function mulK(a,b){let z=0;while(b){if(b&1)z^=a;b>>>=1;a<<=1;if(a&q)a^=poly;}return z;}
function mul(x,y){const a=x&A,b=x>>>14,c=y&A,d=y>>>14,bd=mulK(b,d);return(mulK(a,c)^mulK(eta,bd))|((mulK(a,d)^mulK(b,c)^bd)<<14);}
function pow(x,e){let z=1;while(e){if(e&1)z=mul(z,x);e=Math.floor(e/2);x=mul(x,x);}return z;}
function evalpoly(v,t){let z=0;for(let k=31-Math.clz32(v);k>=0;k--)z=mul(z,t)^((v>>>k)&1);return z;}
ck(pow(g,M)===1&&[3,5,29,43,113,127].every(p=>pow(g,M/p)!==1),"wrong primitive element");
const beta=pow(g,M/15);let z=beta,j=1;for(;j<15;j++,z=mul(z,beta))if(evalpoly(19,z)===0)break;
ck(j<15&&pow(z,16)===z,"no GF16 embedding root");
const gf16=Array.from({length:16},(_,i)=>evalpoly(i,z));ck(new Set(gf16).size===16&&gf16[0]===0&&gf16[1]===1,"bad embedding");
const h=crypto.createHash("sha256");let count=0;
for(const [part,embed]of[[result.subfield14,x=>x],[result.subfield4,x=>gf16[x]]]){
 ck(part.primitive_polynomial===(part.m===14?16427:19),"subfield polynomial mismatch");const seen=new Set();
 for(const [d,b,x,y,z0]of part.six_input_witnesses){
  ck(!seen.has(d),"duplicate rejected residue");seen.add(d);const vals=[x,y,z0].map(embed),out=embed(b);
  ck(new Set(vals.flatMap(a=>[a,a^1])).size===6,"bad fiber");
  for(const v of vals)ck((pow(v,d)^pow(v^1,d))===out,"transported witness failure");
  h.update(JSON.stringify([part.m,d,out,...vals])+"\n");count++;
 }
 const retained=new Set(part.pass_classes.flatMap(p=>p.members));
 function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
 for(let d=1;d<part.field_size-1;d++)if(gcd(d,part.field_size-1)===1)ck(seen.has(d)!==retained.has(d),"improper rejection/retention partition");
}
ck(count===10406,"wrong exclusions");
console.log(JSON.stringify({schema_version:1,target:"oeis-a401119",dimension:28,subfield14_modulus:16427,tower:"u^2+u+512",subfield4_modulus:19,full_field_generator:g,order15_generator:beta,subfield4_generator_image:z,subfield4_root_exponent:j,subfield4_embedding:gf16,dimension14_embedding:"natural A -> packed A+0*u",restriction_witnesses_replayed_in_Gf28:count,independent_full_power_evaluations:6*count,transported_witness_hash_sha256:h.digest("hex"),scope:"Explicit finite fields only; the higher-dimensional classification and Lean bridge are separate."},null,2));
