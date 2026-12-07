"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const data=require("./inputs-58-60.json"),K=10n**13n;
const powers=data.schatten.powers;
function contained(k,lower,upper,den){const p=powers[k-1];assert(BigInt(p[0])*BigInt(den)>=BigInt(lower)*K&&BigInt(p[1])*BigInt(den)<=BigInt(upper)*K);}
contained(2,31146,31148,100000);contained(4,6536,6538,100000);
assert(data['tensor-band-schur'].signedUpper<=25550000);
assert(data['tensor-band-schur'].fullUpper<=25593000);
assert(data['marked-natural-band-gram'].diagonal<=6432000000000&&data['marked-natural-band-gram'].offDiagonal<=189000000000);
const schur=require("./centered-schur-inputs").verify(53,53,18),wick=fs.readFileSync("mixed-interface-wick-current.js","utf8");
assert(wick.includes("const naturalMoments="+JSON.stringify(schur.upper)+", centeredPowers="+JSON.stringify(schur.centered)));
const caps=require("./certified-raw-tiers.json");assert.deepEqual(caps.upper,[478,504,686,882]);
for(const file of ["permutation-dual-capacity-58.js","gram-continued-51.js"]){
 const s=fs.readFileSync(file,"utf8");for(const h of [467,488,633,801])assert(!s.includes("q("+h+",1000)")&&!s.includes('q(".'+h+'")'));
}
for(const r of data.records){const n=r.order,sp=data.esp.find(t=>t.n===n);
 assert(sp.squaredMillionths.length===n+1&&sp.squaredMillionths.every(Number.isSafeInteger));
}
console.log(JSON.stringify({orders:[53],secondBounds:[31146,31148],fourthBounds:[6536,6538],traceDenominator:100000,rawUpper:caps.upper}));
