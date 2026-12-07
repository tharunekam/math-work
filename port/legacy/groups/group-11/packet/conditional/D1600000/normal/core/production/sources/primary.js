'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict'),cp=require('node:child_process');
const read=k=>fs.readFileSync(path.join(__dirname,k),'utf8');
function originals(){const t={};for(let i=0;i<6;i++)for(const [k,s] of Object.entries(JSON.parse(read('initial/stock/part-'+i+'.json')))){if(Object.hasOwn(t,k))assert.equal(t[k],s);t[k]=s;}return t;}
function verifyHigh(x){
 const unit=1193386972819n;
 assert.equal(x.order,48);assert.equal(x.naturalUpper,String(unit));
 assert.ok(x.shelves.shelves.every((r,i,a)=>r.cap>r.lo && (i?r.lo===a[i-1].cap:r.lo===51) && BigInt(Math.round(r.adjustedLower*10000000))*100000n>unit));
 assert.equal(x.shelves.shelves.at(-1).cap,126);
 assert.deepEqual(x.capacity.shelves.map(r=>[r.lo,r.cap]).sort((a,b)=>a[0]-b[0]),[[126,140],[140,160],[160,180]]);
 assert.equal(x.reflection.n,48);assert.equal(x.reflection.finalThreshold,414);
 assert.ok(118000>=51*48**2&&414000<=180*48**2);
}
function run(){
 const raw=originals(),base=require('./order48').open(raw);
 const a=cp.spawnSync(process.execPath,['run.js'],{cwd:path.join(__dirname,'initial'),stdio:'inherit'});
 if(a.status!==0)throw Error('initial natural signature failed');
 const q=base.prerequisites();
 assert.deepEqual(q.calibration,JSON.parse(read('calibration.json')));assert.deepEqual(q.geometry,JSON.parse(read('initial/geometry.json')));
 const h=base.high(q.g);verifyHigh(h);assert.deepEqual(h,JSON.parse(read('high.json')));
 console.log(JSON.stringify({n:48,energyFrom:118,intervalNormalized:['.051','.126'],weightedShelves:h.shelves.shelves.length,capacityShelves:h.capacity.shelves.length,reflectionFrom:414,originalSourceRecalculated:true}));
}
module.exports={originals,verifyHigh};if(require.main===module)run();
