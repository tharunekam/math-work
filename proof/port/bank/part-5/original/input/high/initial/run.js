'use strict';
const fs=require('node:fs'),p=require('node:path'),assert=require('node:assert/strict');
const read=k=>fs.readFileSync(p.join(__dirname,k),'utf8');
const A=Object.assign({},...Array.from({length:6},(_,i)=>JSON.parse(read('stock/part-'+i+'.json'))));
function bound46(raw){const pre='kernel/inputs/';const read=k=>{if(typeof raw[pre+k]!=='string')throw Error(k);return raw[pre+k];};function mod(s){const m={exports:{}};new Function('module','require',s)(m,{});return m.exports;}const stock=mod(read('order49.js')).open(read),top=JSON.parse(stock.A.high['production-inputs.json']);return {read,mod,stock,top};}
const {mod,stock,top}=bound46(A);
const nat=top.data['../../arithmetic/natural-normalized-21-169.json'].rows.find(v=>v.order===46);
const co=top.data['../../arithmetic/exact-cofactor-lags-21-60.json'].find(v=>v.order===46);
assert.equal(co.naturalPermanent,nat.permanent);
assert.ok(BigInt(nat.normalizedUpper)<1198000000000n);
const geometry=mod(read('finite-shape46.js')).verify(JSON.parse(stock.A.low['profile.json']));
const spectral=mod(read('natural46.js')).calculate(46,mod(read('core46.js')),mod(read('all-eigenvalues.js')),mod(read('natural-scale.js')).integerScales);
const ladder=mod(read('reflection-scale.js')).panel(46);
for(const [name,obj] of Object.entries({natural:nat,geometry,spectral,ladder}))assert.deepEqual(obj,JSON.parse(read(name+'.json')));
console.log(JSON.stringify({n:46,normalization:nat.normalizedUpper,geometry:geometry.rows[0],roots:spectral.axes.axes.map(a=>a.brackets.length),highEnergyThreshold:ladder.finalThreshold}));