"use strict";
const assert=require("node:assert/strict"),{permanent,split}=require("./toeplitz-hooks.cjs");
function brute(f){const used=Array(f.length).fill(false);function walk(i){if(i===f.length)return 1n;let z=0n;for(let j=0;j<f.length;j++)if(!used[j]&&j!==i){used[j]=true;z+=BigInt(f[Math.abs(j-i)])*walk(i+1);used[j]=false;}return z;}return walk(0);}
let bruteCases=0,splitCases=0;for(let n=2;n<=8;n++)for(let k=0;k<18;k++){const f=Array.from({length:n},(_,i)=>i?((31*k+11*i)%13)-3:0);assert.equal(permanent(f).value,brute(f));bruteCases++;}
for(let n=2;n<=9;n++)for(let i=0;i<6;i++){const f=Array.from({length:n},(_,j)=>j),g=f.slice();for(let j=1;j<n;j++){if(j%3===1)f[j]=(j+i)%7-1;if(j>=n-2)g[j]=(j+2*i)%5;}const h=f.map((v,j)=>g[j]+v-j);assert.equal(permanent(h).value,split(h,f).value);splitCases++;}
const f=Array.from({length:32},(_,j)=>j),n=permanent(f);assert.equal(n.value,36246422752472556607508327621511845870780840422410747573367243538432n);
console.log(JSON.stringify({bruteCases,splitCases,n:32,natural:String(n.value),peak:n.peak}));
