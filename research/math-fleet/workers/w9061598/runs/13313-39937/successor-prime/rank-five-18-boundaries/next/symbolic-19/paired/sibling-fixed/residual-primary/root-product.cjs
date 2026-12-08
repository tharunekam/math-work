"use strict";
const fs = require("node:fs"),path = require("node:path"),assert = require("node:assert/strict");
const read = n => JSON.parse(fs.readFileSync(path.join(__dirname,n)));
const plan=read("intervals.json");
const {progressionProduct}=require("../../../../../../rank-six-shorter/paired/progression-product/fast-residual-progression.cjs");
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
function check(i,block=8192){
 const {first,last}=plan.fresh[i],count=last-first+1;
 const start=13313n+39936n*BigInt(first);
 const p=progressionProduct(C,start,39936n,count,block);
 let a=BigInt(p.residue),b=C;while(b)[a,b]=[b,a%b];
 return {i,first,last,count,block,...p,gcd:String(a)};
}
if(require.main===module){const i=Number(process.argv[2]),block=Number(process.argv[3]||8192),v=check(i,block);if(process.argv[4])assert.deepEqual(v,read(process.argv[4]));console.log(JSON.stringify(v));}
module.exports={check};
