'use strict';
const fs=require('node:fs'),p=require('node:path'),assert=require('node:assert/strict');
const read=k=>fs.readFileSync(p.join(__dirname,k),'utf8');
const A=Object.assign({},...Array.from({length:6},(_,i)=>JSON.parse(read('stock/part-'+i+'.json'))));
function bound47(raw){const pre='kernel/inputs/';const read=k=>{if(typeof raw[pre+k]!=='string')throw Error(k);return raw[pre+k];};function mod(s){const m={exports:{}};new Function('module','require',s)(m,{});return m.exports;}const stock=mod(read('order49.js')).open(read),top=JSON.parse(stock.A.high['production-inputs.json']);return {read,mod,stock,top};}
const {mod,stock,top}=bound47(A);
const nat=top.data['../../arithmetic/natural-normalized-21-169.json'].rows.find(v=>v.order===47);
const co=top.data['../../arithmetic/exact-cofactor-lags-21-60.json'].find(v=>v.order===47);
assert.equal(co.naturalPermanent,nat.permanent);
assert.ok(BigInt(nat.normalizedUpper)<1198000000000n);
const geometry=mod(read('finite-shape47.js')).verify(JSON.parse(stock.A.low['profile.json']));
const spectral=mod(read('natural47.js')).calculate(47,mod(read('core47.js')),mod(read('all-eigenvalues.js')),mod(read('natural-scale.js')).integerScales);
const ladder=mod(read('reflection-scale.js')).panel(47);
for(const [name,obj] of Object.entries({natural:nat,geometry,spectral,ladder}))assert.deepEqual(obj,JSON.parse(read(name+'.json')));
console.log(JSON.stringify({n:47,normalization:nat.normalizedUpper,geometry:geometry.rows[0],roots:spectral.axes.axes.map(a=>a.brackets.length),highEnergyThreshold:ladder.finalThreshold}));