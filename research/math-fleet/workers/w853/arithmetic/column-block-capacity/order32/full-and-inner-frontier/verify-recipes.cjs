"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),assert=require("node:assert/strict");
const load=require("./loader"),stock=require("./stock-inputs.json"),solve=require("./solve32.cjs").solve;
const fast=fs.readFileSync(path.join(__dirname,"candidate-common-denominator.js"),"utf8");
const data=require("./recipe-receipts.json");const seen=[];let strict=0n,identity=0n,open=0n;
for(const q of data){
 for(const p of seen){const n=Math.min(q.prefix.length,p.length);assert.notDeepEqual(p.slice(0,n),q.prefix.slice(0,n));}
 seen.push(q.prefix);const z=solve(load,stock,fast,q.prefix,q.budget),s=Buffer.from(JSON.stringify(z)+"\n");
 assert.equal(s.length,q.rawBytes);assert.equal(crypto.createHash("sha1").update("blob "+s.length+"\0").update(s).digest("hex"),q.rawBlob);
 assert.deepEqual(z.certified,q.verdict);assert.equal(q.stockCuts,z.p.cuts.length);assert.equal(q.profileCount,z.p.profiles.length);assert.equal(q.fullTerminalChecks,z.ends.length);
 let expected=1n;for(let k=2;k<=31-q.prefix.length;k++)expected*=BigInt(k);
 assert.equal(BigInt(q.verdict.strict)+BigInt(q.verdict.identity)+BigInt(q.verdict.open),expected);
 strict+=BigInt(q.verdict.strict);identity+=BigInt(q.verdict.identity);open+=BigInt(q.verdict.open);
}
console.log(JSON.stringify({n:32,recipes:seen.length,strict:String(strict),identity:String(identity),open:String(open)}));
