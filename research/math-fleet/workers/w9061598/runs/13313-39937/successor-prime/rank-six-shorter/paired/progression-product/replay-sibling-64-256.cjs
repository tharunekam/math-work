"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const {scan}=require("./fast-residual-progression.cjs");
const here=name=>path.join(__dirname,name);
const expected=JSON.parse(fs.readFileSync(here("sibling-64-256-complete.json"),"utf8"));
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n), gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
let k=expected.firstK,product=1n;
const options=JSON.parse(fs.readFileSync(path.resolve(__dirname,"../../../fixed-primary-overlap/complete.json"),"utf8")).finalPairOptions;
const candidate=options.find(x=>x.kind==="sibling"&&x.j==="64"&&x.j2==="256");
assert.equal(Number(candidate.firstK),k);assert.equal(Number(candidate.lastK),expected.lastK);
for(const file of expected.slabs){
 const data=fs.readFileSync(here(file.file)),hash=crypto.createHash("sha256").update(data).digest("hex");
 assert.equal(hash,file.sha256);
 const row=JSON.parse(data.toString()),s=row.receipt||row.single;
 assert.equal(s.firstK,k);assert.equal(row.firstK,k);assert.equal(file.firstK,k);
 assert.equal(file.lastK,row.lastK);assert.equal(row.lastK,k+s.count-1);
 assert.equal(gcd(C,BigInt(s.residue)),1n);assert.equal(s.gcd,"1");
 if(process.argv.includes("--full"))assert.deepEqual(scan(k,s.count,s.block),s);
 product=product*BigInt(s.residue)%C;k=row.lastK+1;
}
assert.equal(k-1,expected.lastK);assert.equal(k-expected.firstK,expected.parameters);
assert.equal(String(product),expected.productResidue);assert.equal(gcd(C,product),1n);
console.log(expected.parameters,"consecutive progression factors; gcd",expected.gcd);
