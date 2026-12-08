"use strict";
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const files=(dir,re)=>fs.readdirSync(path.join(__dirname,dir)).filter(x=>re.test(x)).sort().map(x=>read(dir+"/"+x));
const prior="../../rank-six-34-directed";
const {symbolicContext}=require(prior+"/symbolic/trace.cjs");
const {makeCharacterSieve}=require(prior+"/symbolic/character-sieve.cjs");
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



function liftContext(oldPool,pool) {
  const old=symbolicContext(oldPool);
  const powers=[...new Set([1,2,3,4,5].flatMap(t=>Array.from({length:30},(_,i)=>t*(2*i+1))))].sort((a,b)=>a-b);
  const named=new Set(oldPool), added=pool.filter(q=>!named.has(q));
  assert.equal(new Set(pool).size,pool.length);
  assert.ok(oldPool.every(q=>pool.includes(q)));
  const ratio=added.reduce((a,q)=>a*BigInt(q),1n)*powers.filter(x=>!old.powers.includes(x))
    .reduce((a,x)=>a*(4n**BigInt(x)*old.C+1n),1n);
  return {old,powers,ratio,full:old.full*ratio};
}
function check() {
  const pool=read("../short-geometry.json").pool, oldPool=read(prior+"/extended-geometry.json").pool;
  const c=read("crt-inputs.json"), lift=read("lift.json"), result=read("completed-exclusion.json");
  const context=liftContext(oldPool,pool), {old,ratio,full}=context;
  assert.equal(oldPool.length,524);assert.equal(pool.length,589);
  assert.deepEqual(context.powers,lift.powers);assert.equal(context.powers.length,130);
  assert.equal(old.full.toString(2).length,lift.originalExponentBits);
  assert.equal(ratio.toString(2).length,lift.newOuterRatioBits);
  assert.equal(full.toString(2).length,lift.exponentBits);
  const primes=[...c.firstWheel,...c.secondWheel,...c.otherGroups.flat()].sort((a,b)=>a-b);
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
  for(const d of primes) {
    const row=read("character-"+d+".json"), base=read(prior+"/symbolic/character-"+d+".json");
    assert.equal(base.d,d);assert.equal(row.d,d);assert.equal(row.trace,base.trace);
    assert.equal(row.requiredLegendre,base.requiredLegendre);assert.equal(row.gcd,"1");
    assert.equal(gcd(BigInt(row.residue)-2n,old.C),1n);assert.equal(row.exponentBits,lift.exponentBits);
    assert.equal(row.baseExponentBits,lift.originalExponentBits);assert.equal(row.outerExponentBits,lift.newOuterRatioBits);
    if(process.argv.includes("--full")||process.argv.includes("--traces")) {
      const t=BigInt(base.residue);
      assert.equal(String(tracePair(t,ratio,old.C)),row.residue);assert.equal(String(quadraticTrace(t,ratio,old.C)),row.residue);
    }
  }
  const before=read(prior+"/symbolic/crt-complete.json");
  assert.equal(c.firstK,before.highK+1);assert.equal(c.previous,before.highK);
  const rows=files("crt",/\.json$/).sort((a,b)=>a.firstA-b.firstA);
  const sieve=process.argv.includes("--full")?makeCharacterSieve(old.C,c.firstWheel,c.secondWheel,c.otherGroups):null;
  let cursor=0,merged=0,divisions=0,steps=[0,0,0];
  for(const row of rows) {
    assert.equal(row.firstK,c.firstK);assert.equal(row.lastK,c.lastK);
    assert.equal(row.firstA,cursor);cursor=Math.min(cursor+c.chunk,c.expectedWheelClasses);
    assert.equal(row.lastA,cursor);assert.equal(row.divisions,row.after[2]);assert.deepEqual(row.divisors,[]);
    assert.deepEqual(row.wheelClasses,[4303530,5241600]);assert.deepEqual(row.wheelPeriods,[359453039,1162348565]);
    if(sieve)assert.deepEqual(sieve.scan(row.firstA,row.lastA,row.firstK,row.lastK),row);
    merged+=row.merged;divisions+=row.divisions;steps=steps.map((v,i)=>v+row.after[i]);
  }
  assert.equal(cursor,c.expectedWheelClasses);assert.equal(rows.length,66);
  assert.deepEqual(result.extension,{firstK:c.firstK,lastK:c.lastK,parameters:c.lastK-c.firstK+1,shards:rows.length,merged,after:steps,exactDivisions:divisions,divisors:[]});
  assert.deepEqual(result.combined,{parameters:c.lastK-before.lowK+1,merged:merged+before.merged,exactDivisions:divisions+before.exactDivisions,divisors:[]});
  const step=p=>files("../"+p,/^range-\d+\.json$/).flatMap(x=>x.rows).filter(x=>x.forms?.length);
  const all=[...step("level2-33"),...step("level3-32")],early=step("level2-32");
  assert.equal(all.length,102);assert.equal(all.flatMap(z=>z.forms).length,275);assert.equal(early.length,1);
  for(const row of [...all,...early])for(const f of row.forms){
    assert.ok(["4","16","64","256","1024"].includes(f.j));
    assert.ok(BigInt(f.firstK)>=BigInt(before.lowK)&&BigInt(f.lastK)<=BigInt(c.lastK));
  }
  console.log(primes.length+" character certificates; "+result.combined.parameters+
    " enclosed k; "+result.combined.exactDivisions+" exact cofactor divisions and zero hits");
}
module.exports={liftContext};
if(require.main===module)check();
