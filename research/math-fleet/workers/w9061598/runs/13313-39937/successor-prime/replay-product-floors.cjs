"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {progressionProduct}=require("./fast-residual-progression.cjs");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const A=(13313n**64n+1n)/2n,B=(39937n**64n+1n)/2n;
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
for(const [name,modulus,step,offset,indices,receipt] of [
 ["fixed-layers-to-2p40",A*B,128n,1n,[0,1,2,3,4,5,6,7,8],"result.json"],
 ["full-residual-progressions",C,39936n,13313n,[5,6,7,8,9,10,11,12],"floor-2p50.json"]]){
 const r=read(name+"/"+receipt),start=BigInt(r.lowerExclusive),end=BigInt(r.upperInclusive);
 let k=(start-offset)/step+1n,total=0n,product=1n;
 assert.equal(k,BigInt(r.firstK));assert.equal(indices.length,r.segments);
 for(const i of indices){
   const x=read(name+"/segment-"+String(i).padStart(2,"0")+".json");
   assert.equal(k,BigInt(x.firstK));assert.ok(Number.isSafeInteger(x.count)&&x.count>0);
   const first=offset+step*k,last=first+step*(BigInt(x.count)-1n);
   assert.equal(BigInt(x.firstR??x.firstQ),first);assert.equal(BigInt(x.lastR??x.lastQ),last);
   assert.equal(x.blocks*x.block+x.tail,x.count);
   const v=BigInt(x.residue);assert.ok(0n<=v&&v<modulus);assert.equal(gcd(v,modulus),1n);
   if(modulus===C)assert.equal(x.gcd,"1");else{assert.equal(x.gcdA,"1");assert.equal(x.gcdB,"1")}
   if(process.argv.includes("--full"))assert.equal(progressionProduct(modulus,first,step,x.count,x.block).residue,x.residue);
   k+=BigInt(x.count);total+=BigInt(x.count);product=product*v%modulus;
 }
 assert.equal(k,(end-offset)/step+1n);assert.equal(k,BigInt(r.nextIndex));assert.equal(total,BigInt(r.parameters));
 assert.equal(String(product),r.combinedResidue);assert.equal(gcd(product,modulus),1n);assert.equal(r.gcd,"1");
 console.log(name,total.toString(),"consecutive parameters, aggregate gcd 1");
}
