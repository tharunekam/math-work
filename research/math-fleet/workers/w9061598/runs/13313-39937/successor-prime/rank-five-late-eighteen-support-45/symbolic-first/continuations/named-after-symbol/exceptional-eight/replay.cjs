"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const dir=__dirname,late=path.resolve(dir,"../../../.."),base=path.resolve(late,".."),read=(d,n)=>JSON.parse(fs.readFileSync(path.join(d,n),"utf8"));
const {progressionProduct}=require(path.join(base,"fast-residual-progression.cjs")),plan=read(dir,"plan.json"),known=read(path.join(late,"named-nineteen","affine"),"exceptional-26626.json");
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
for(const [i,lo,hi] of plan.originalEight){const pieces=[...known.covered,...plan.gaps].map(p=>p.map(BigInt)).sort((a,b)=>a[0]<b[0]?-1:1);let cursor=BigInt(lo);for(const [a,b] of pieces){if(a<=cursor&&b>=cursor)cursor=b+1n;}assert(cursor>BigInt(hi),"uncovered original interval "+i);}
for(const [c,w,p] of plan.rejectedResidues){const r=13313n+39936n*BigInt(c),q=26626n*r-1n;assert.equal((w==="r"?r:q)%BigInt(p),0n);}
const keep=Array.from({length:35},(_,i)=>String(i)).filter(c=>!plan.rejectedResidues.some(x=>x[0]===c));
assert.equal(keep.length,15);
for(const [i,h] of plan.progressions.entries()){const f=BigInt(h.first),l=BigInt(h.last),m=35n,[a,b]=plan.gaps[h.gap].map(BigInt);
 assert(keep.includes(h.remainder));assert.equal(f%m,BigInt(h.remainder));assert.equal(l%m,BigInt(h.remainder));assert(f>=a&&f-m<a&&l<=b&&l+m>b);assert.equal((l-f)/m+1n,BigInt(h.count));
 if(process.argv[2]!==undefined&&Number(process.argv[2])===i){const out=progressionProduct(C,13313n+39936n*f,39936n*m,h.count,8192),v={i,...h,block:8192,...out,gcd:String(gcd(C,BigInt(out.residue)))};assert.equal(v.gcd,"1");assert.deepEqual(v,read(dir,"sector-"+String(i).padStart(2,"0")+".json"));}}
for(let g=0;g<2;g++)assert.deepEqual(plan.progressions.filter(h=>h.gap===g).map(h=>h.remainder).sort(),[...keep].sort());
console.log("Verified closed intervals, residue partition and optional exact sector",process.argv[2]);
