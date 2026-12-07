"use strict";
const fs=require("node:fs"),path=require("node:path");
const {primitiveLucas,proveSmallPrime}=require("./verify-primitive-progression.js");
const {makePairRing,evenOrdinaryTest,auditOrdinaryTest}=require("./verify-composite-lucas-fibers.js");
const {checkDiscriminant}=require("./verify-fiber-discriminants.js");
function auditInputs(source,full=false){
 const C=BigInt(source.residual),D=713,S=[23,31];
 function same(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error("input receipt mismatch");}
 same(source.support,S);if(source.mode!==3||source.index!==3*D||C<=1n)throw Error("primitive index");
 let q=primitiveLucas(S,3);
 if(String(q)!==source.full)throw Error("primitive quotient");
 for(const [v,e] of source.factors){const p=BigInt(v);if(!proveSmallPrime(p)||e!==1||q%p)throw Error("prime factor");q/=p;if(q%p===0n)throw Error("valuation");}
 if(q!==C||new Set(source.factors.map(x=>x[0])).size!==3)throw Error("cofactor");
 const {f,A}=makePairRing(C,S),md=x=>(x%C+C)%C;
 same(checkDiscriminant(C,A),source.ordinary_discriminant);if(source.ordinary_discriminant.gcd!=="1")throw Error("ordinary collision");
 for(const a of A)if(evenOrdinaryTest(a,D,C)||auditOrdinaryTest(a,D,C))throw Error("Lucas polynomial membership");
 function z(j,b){return f[6*b+j]**2n%C;}
 same(source.phase_transfers.map(t=>t.j),[0,1,2,3,4,5]);
 for(const t of source.phase_transfers){if(![0,1].includes(t.base)||Math.abs(t.sign)!==1)throw Error("affine relabeling");
  for(let b=0;b<D;b++){const b1=((t.sign*b+t.offset)%D+D)%D;if(md(z(t.j,b)-z(t.base,b1))!==BigInt(t.shift))throw Error("phase transfer");}}
 function pow(a,k){let z=1n;while(k){if(k&1n)z=z*a%C;a=a*a%C;k>>=1n;}return z;}
 if(source.direct_cross_tests.length!==6)throw Error("cross tests missing");
 for(const t of source.direct_cross_tests){const delta=md(z(t.phase,t.left)-z(t.phase,t.right));let v=1n;
  for(const a of A)v=v*evenOrdinaryTest(a+delta,D,C)%C;
  if(v!==BigInt(t.residue)*pow(5n,BigInt(D*A.length))%C||t.gcd!=="1"||t.ordered_pairs!==A.length**2)throw Error("direct product normalization");
  if(t.phase===0&&String(v)!==source.example_normalized_product)throw Error("reference product");
  if(full){let direct=1n;for(const x of A){let b=1n;for(let k=0;k<A.length;k++){b*=x+delta-A[k];if(k%8===7||k+1===A.length){direct=direct*(b%C)%C;b=1n;}}}if(md(direct)!==BigInt(t.residue))throw Error("direct difference receipt");}
 }
 return {ordinary:A.length,phases:6,cofactor_digits:String(C).length,unit_discriminant:true};
}
module.exports={auditInputs};
if(require.main===module){const source=JSON.parse(fs.readFileSync(path.join(__dirname,"composite-2139-source.json"),"utf8"));console.log(auditInputs(source,process.argv.includes("--full")));}
