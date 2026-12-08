"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {progressionProduct}=require("../fast-residual-progression.cjs");
const N=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
let limit=1n<<51n;
for(const file of fs.readdirSync(__dirname).filter(x=>/^range-\d+\.json$/.test(x)).sort()){
 const q=JSON.parse(fs.readFileSync(path.join(__dirname,file),"utf8")),a=BigInt(q.first),end=BigInt(q.last),k=BigInt(q.firstK);
 assert.equal(BigInt(q.priorInclusive),limit);
 assert.equal(k,(limit-13313n)/39936n+1n);
 assert.equal(a,13313n+39936n*k);
 assert.equal(end,a+39936n*(BigInt(q.count)-1n));
 assert.equal(BigInt(q.lastK),k+BigInt(q.count)-1n);
 assert.equal(BigInt(q.nextInclusive),end+39936n-1n);
 const product=progressionProduct(N,a,39936n,q.count,q.block);
 assert.equal(product.residue,q.residue);assert.equal(product.blocks,q.blocks);assert.equal(product.tail,q.tail);
 assert.equal(gcd(BigInt(product.residue),N),1n);assert.equal(q.gcd,"1");limit=BigInt(q.nextInclusive);
}
console.log("Every residual divisor congruent to 13313 modulo 39936 exceeds "+limit);
