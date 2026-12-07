"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {scan}=require("../fast-residual-progression.cjs");
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),m=39936n,c=13313n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
const files=fs.readdirSync(__dirname).filter(f=>/^segment-[0-9]+\.json$/.test(f)).sort((a,b)=>Number(a.match(/[0-9]+/)[0])-Number(b.match(/[0-9]+/)[0]));
assert.ok(files.length>0);
const first=(2n**48n+1n-c+m-1n)/m;
let cursor=first,product=1n;
for(const [i,name] of files.entries()){
 assert.equal(Number(name.match(/[0-9]+/)[0]),i);
 const row=JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
 assert.equal(BigInt(row.firstK),cursor);
 assert.ok(Number.isSafeInteger(row.count)&&row.count>0);
 assert.equal(BigInt(row.firstR),m*cursor+c);
 cursor+=BigInt(row.count);
 assert.equal(BigInt(row.nextIndex),cursor);
 assert.equal(BigInt(row.lastR),m*(cursor-1n)+c);
 const residue=BigInt(row.residue);assert.ok(residue>=0n && residue<C);
 assert.equal(String(gcd(residue,C)),row.gcd);assert.equal(row.gcd,"1");
 if(process.argv.includes("--full")){
   const recomputed=scan(row.firstK,row.count,row.block);
   assert.equal(recomputed.residue,row.residue);
   assert.equal(recomputed.blocks,row.blocks);assert.equal(recomputed.tail,row.tail);
 }
 product=product*residue%C;
}
assert.equal(gcd(product,C),1n);
console.log(JSON.stringify({segments:files.length,firstIndex:String(first),lastIndex:String(cursor-1n),progressionTerms:String(cursor-first),lastR:String(m*(cursor-1n)+c),productModC:String(product),gcd:"1"}));
