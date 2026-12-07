"use strict";
const fs=require('node:fs'),assert=require('node:assert/strict'),profile=require('./natural-profile/profile.json'),shape=require('./interpolation-shape'),{mixed}=require('./permutation-dual-capacity-58');
const base=fs.readFileSync('full-odd-block-conditional.js','utf8'),from='const caps=[25,35,45,48,50,52,53,54,55]',tab=[[55,54],[57,55],[60,57],[70,60],[85,70],[100,85],[126,100]];
assert(base.includes(from));const hi='full-odd-range-helper.js';fs.writeFileSync(hi,base.replace(from,'const caps='+JSON.stringify(tab.map(x=>x[0]))));const cp=require('node:child_process');const full=JSON.parse(cp.execFileSync(process.execPath,[hi,'53'],{encoding:'utf8'}));
const rows=[];for(let i=0;i<tab.length;i++){const [cap,lo]=tab[i];assert(full.rows[i][0]===cap);const A=BigInt(full.rows[i][1]),gain=BigInt(mixed(53,53,cap,lo,shape.verify(profile,53,cap)).weightedUnits);
const a=BigInt(lo)*(256n*gain-10000000n),b=2560000000000n;assert(a>0n);let pow=1n,den=1n,s=1n,t=1n;
for(let j=1n;j<=8n;j++){pow*=a;den*=j*b;s=s*den+pow*t;t*=den;}
const lower=A*s/t;assert(lower>1193141364729n,'reflected '+cap+' floor '+lower);rows.push([cap,lo,String(A),String(gain),String(lower)]);}
console.log(JSON.stringify({orders:[53,53],interval:['.054','.126'],orphan:full,rows}));
