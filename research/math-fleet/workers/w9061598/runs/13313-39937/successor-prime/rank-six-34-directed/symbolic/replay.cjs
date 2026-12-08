"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const {symbolicContext,symbolicTrace}=require("./trace.cjs");
const {makeCharacterSieve}=require("./character-sieve.cjs");
const full=process.argv.includes("--full"),c=read("crt-inputs.json"),pool=read("../extended-geometry.json").pool,ctx=symbolicContext(pool);
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
function quadraticTrace(t, e, modulus){
 let a=0n, b=1n;
 for(const bit of e.toString(2)){
   const aa=(a*a)%modulus, ab=(a*b)%modulus, bb=(b*b)%modulus;
   const c=(t*aa+2n*ab)%modulus,d=(bb-aa)%modulus;
   if(bit==="1"){a=(t*c+d)%modulus;b=-c}else{a=c;b=d}
 }
 return ((t*a+2n*b)%modulus+modulus)%modulus
}

function tracePair(t,e,n) {
  let x=2n,y=t;
  for (const bit of e.toString(2)) {
    const xy=(x*y-t)%n;
    if (bit==="0") { x=(x*x-2n)%n; y=xy; }
    else { x=xy; y=(y*y-2n)%n; }
  }
  return (x+n)%n;
}



const ds=[...c.firstWheel,...c.secondWheel,...c.otherGroups.flat()].sort((a,b)=>a-b);
assert.equal(new Set(ds).size,20);assert.equal(ctx.powers.length,110);
const sieve=full?makeCharacterSieve(ctx.C,c.firstWheel,c.secondWheel,c.otherGroups):null;
for(const d of ds){
 const row=read("character-"+d+".json"),p=BigInt(d),reduced=ctx.C%p,hasSquare=Array.from({length:d-1},(_,i)=>BigInt(i+1)**2n%p).includes(reduced);
 assert.equal(row.d,d);assert.equal(row.requiredLegendre,hasSquare?1:-1);assert.ok(reduced>0n);
 assert.equal(row.exponentBits,ctx.full.toString(2).length);assert.equal(gcd(ctx.C,BigInt(row.residue)-2n),1n);assert.equal(row.gcd,"1");
 if(full)assert.deepEqual(symbolicTrace(d,ctx,tracePair,quadraticTrace),row);
}
const names=fs.readdirSync(path.join(__dirname,"crt")).filter(x=>x.endsWith(".json")).sort();
const all=names.map(f=>read("crt/"+f)).sort((a,b)=>a.firstA-b.firstA);let cursor=0,merged=0,after=[0,0,0],divisions=0;
for(const row of all){
 assert.equal(row.firstA,cursor);assert.equal(row.lastA,Math.min(cursor+c.chunk,c.expectedWheelClasses));assert.equal(row.firstK,c.firstK);assert.equal(row.lastK,c.lastK);
 assert.deepEqual(row.wheelClasses,[4303530,5241600]);assert.deepEqual(row.wheelPeriods,[359453039,1162348565]);assert.deepEqual(row.divisors,[]);assert.equal(row.divisions,row.after[2]);
 if(full)assert.deepEqual(sieve.scan(row.firstA,row.lastA,row.firstK,row.lastK),row);
 merged+=row.merged;after=after.map((x,i)=>x+row.after[i]);divisions+=row.divisions;cursor=row.lastA;
}
assert.equal(cursor,c.expectedWheelClasses);const bound=read("crt-complete.json");assert.equal(all.length,66);assert.equal(merged,bound.merged);assert.deepEqual(after,bound.after);assert.equal(divisions,bound.exactDivisions);
const forms=fs.readdirSync(path.join(__dirname,"..")).filter(s=>/^range-\d+\.json$/.test(s)).flatMap(s=>read("../"+s).records).filter(z=>z.forms.length);
assert.equal(forms.length,28);assert.equal(forms.flatMap(z=>z.forms).length,71);for(const row of forms)for(const f of row.forms){assert.ok(BigInt(f.firstK)>=BigInt(c.firstK));assert.ok(BigInt(f.lastK)<=BigInt(c.lastK));assert.ok(["4","16","64","256"].includes(f.j));}
console.log(ds.length,"unit gcds with exponent bits",ctx.full.toString(2).length,"and",all.length,"contiguous CRT shards;",divisions,"final C divisions and zero factors");
