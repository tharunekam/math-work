'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const base=__dirname,dual=JSON.parse(fs.readFileSync(path.join(base,'prior-third-prefix-duals.json')));
const range=(a,b)=>Array.from({length:b-a+1},(_,i)=>i+a),fact=n=>Array.from({length:n},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n);
const N=29,archived=[],pending=[],thirds=[];
for(let i=1;i<=N;i++)for(let j=1;j<=N;j++)if(i!==j){const prefix=[i,j];if(i>=4||(i<=2&&j>=6)||(i===3&&j>=17))archived.push(prefix);else pending.push(prefix);}
const six=[1,2].flatMap(i=>[3,4,5].map(j=>[i,j]));
const seventeen=[[1,2],[2,1],...range(1,16).filter(j=>j!==3).map(j=>[3,j])];
const key=p=>p.join(',');assert.deepEqual(pending.map(key).sort(),[...six,...seventeen].map(key).sort());
const floor=p=>{const rest=range(1,N).filter(x=>!p.includes(x));return [...p,...rest].reduce((s,d,i)=>s+(d-i-1)**2,0);};
const threshold=164,byEnergy=pending.filter(p=>floor(p)>=threshold),left=pending.filter(p=>floor(p)<threshold);
assert.deepEqual(byEnergy,[[3,14],[3,15],[3,16]]);assert.deepEqual(byEnergy.map(floor),[166,192,220]);
const leftSet=new Set(left.map(key));for(const r of dual)if(leftSet.has(key(r.prefix.slice(0,2))))thirds.push(r.prefix);
assert.equal(new Set(thirds.map(key)).size,thirds.length);assert.equal(thirds.length,5);
const total=fact(29),f=fact(27),g=fact(26),arch=BigInt(archived.length)*f,newly=BigInt(byEnergy.length)*f,small=BigInt(thirds.length)*g;
const out={order:30,total:String(total),archivedWholeSecondCylinders:archived.length,archivedWholeCylindersMass:String(arch),previouslyUncoveredWholeSecondCylinders:pending.length,native17:seventeen,native6:six,energyThreshold:threshold,directEnergy:byEnergy.map((prefix,i)=>({prefix,minimum:floor(prefix),weight:String(f)})),strictFromThreeWholePrefixes:String(newly),previousThirdCertificatesInsideRemaining:thirds,thirdMass:String(small),strictInThisDisjointLedger:String(arch+newly+small),outsideThisLedger:String(total-arch-newly-small)};
if(arch+BigInt(pending.length)*f!==total||total-arch-newly-small!==20n*f-5n*g)throw Error('factorial census');
module.exports=out;if(require.main===module)console.log(JSON.stringify(out,null,2));
