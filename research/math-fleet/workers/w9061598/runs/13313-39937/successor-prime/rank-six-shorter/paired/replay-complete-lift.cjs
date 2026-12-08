"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {execFileSync} = require("node:child_process");
const read = f => JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
const target=read("complete-lift.json"), crt=read("../../rank-six-34-directed/symbolic/crt-complete.json");
const wheels=read("../symbolic/crt-inputs.json"), ds=[...wheels.firstWheel,...wheels.secondWheel,...wheels.otherGroups.flat()].sort((a,b)=>a-b);
assert.deepEqual(ds,target.discriminants);
assert.equal(ds.length,20);
const {liftedExponent}=require("./affine-lucas.cjs");
const pairs=read("../../fixed-primary-overlap/complete.json").finalPairOptions;
const lift=liftedExponent(C,pairs);
assert.equal(lift.count,150);assert.equal(lift.ratio.toString(2).length,480753);
const {liftContext}=require("../symbolic/replay-complete.cjs");
const old=liftContext(read("../../rank-six-34-directed/extended-geometry.json").pool,read("../short-geometry.json").pool);
assert.equal(old.full.toString(2).length,656638);
assert.equal((old.full*lift.ratio).toString(2).length,1137390);
for(const d of ds){
  const r=read("characters/character-"+d+".json"),o=read("../symbolic/character-"+d+".json");
  assert.equal(r.d,d);assert.equal(r.originalTrace,o.trace);assert.equal(r.oldResidue,o.residue);
  assert.equal(r.requiredLegendre,o.requiredLegendre);assert.equal(r.exponentBits,1137390);
  assert.equal(r.oldExponentBits,656638);assert.equal(r.outerExponentBits,480753);
  assert.equal(gcd(C,BigInt(r.residue)-2n),1n);assert.equal(r.gcd,"1");
}
assert.deepEqual(target.exactCRT,{firstK:crt.lowK,lastK:crt.highK,parameters:crt.progressionParameters,exactDivisions:crt.exactDivisions,hits:crt.divisors});
assert.equal(crt.exactDivisions,5296281);assert.deepEqual(crt.divisors,[]);
for(const z of pairs){assert.ok(BigInt(z.firstK)>=BigInt(crt.lowK));assert.ok(BigInt(z.lastK)<=BigInt(crt.highK));}
const count=zs=>zs.reduce((v,z)=>v+BigInt(z.lastK)-BigInt(z.firstK)+1n,0n);
const closed=pairs.filter(x=>x.kind==="descendant"),remaining=pairs.filter(x=>x.kind==="sibling");
assert.deepEqual(closed,target.closed);assert.deepEqual(remaining,target.remaining);
assert.equal(count(closed),BigInt(target.closedParameterEntries));assert.equal(count(remaining),BigInt(target.remainingParameterEntries));
const words=read("words.json"), fixed=read("descendant-fixed.json"), companion=read("descendant-companions.json");
assert.deepEqual(words.fixedHits,[]);assert.deepEqual(words.divisors,[]);assert.equal(Math.max(...words.rows.map(x=>x.cap)),2821);
assert.deepEqual(target.pairWordCaps,words.rows.map(x=>({j:x.j,other:x.j2||x.d,kind:x.kind,cap:x.cap})));
assert.equal(fixed.out.length,10);assert.equal(fixed.out.filter(x=>!x.admissibleD.length).length,9);
assert.equal(fixed.quadratics.length,32);assert.equal(fixed.quartics.length,7);assert.deepEqual(fixed.need,[]);
assert.equal(companion.reduce((v,x)=>v+x.exactDivisions,0),19713);assert.deepEqual(companion.flatMap(x=>x.hits),[]);
assert.deepEqual([2821-1507-424+2278,2821-1507-424+2038,2821-424+490],[3168,2928,2887]);
if(process.argv.includes("--full")){
  for(const [file,args] of [["affine-lucas.cjs",[]],["word-test.cjs",[]],["replay-descendant.cjs",[]],["../../rank-six-34-directed/symbolic/replay.cjs",["--full"]]]){
    execFileSync(process.execPath,[path.resolve(__dirname,file),...args],{cwd:__dirname,stdio:"inherit"});
  }
}
console.log("20 unit gcds; 5296281 earlier exact C divisions; 5 descendant forms excluded; 5 sibling alternatives remain.")
