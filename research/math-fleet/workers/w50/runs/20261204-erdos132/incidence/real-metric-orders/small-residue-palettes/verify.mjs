import fs from "node:fs";
import assert from "node:assert/strict";
const here=new URL('./',import.meta.url),read=f=>JSON.parse(fs.readFileSync(new URL(f,here),'utf8'));
function checkMu(word,n,k){
 const freqs=new Map;const M=Array.from({length:n},()=>Array(n).fill(-1));let id=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let c=+word[id++];M[i][j]=M[j][i]=c;freqs.set(c,(freqs.get(c)||0)+1)}
 if(freqs.size>k+1)return null;
 if(n*(n-1)/2-(freqs.size===k+1?Math.min(...freqs.values()):0)<=k*n)return null;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let l=0;l<j;l++)if(M[i][j]===M[i][l]&&M[i][j]===M[j][l])return null;
 return [...freqs.values()].sort((a,b)=>a-b);
}
const small=read("small-rows.json"),medium=read("../../../certificates/small-palette/public-282-embedding-frequency-replay.json").rows,large=fs.readFileSync(new URL("../../../certificates/small-palette/small-physical-spectra.jsonl",here),"utf8").trim().split("\n").map(JSON.parse);
const counts=[];
for(let k=2;k<=6;k++)for(let n=2*k+2;n<=16;n++){
 const rows=n<=10?small[n].map(u=>u[1]):n<=13?medium.filter(u=>u.n===n).map(u=>u.labelled_upper_triangle):large.filter(u=>u.n===n).map(u=>u.lex_word);
 let applicable=0,candidates=0,bad=0;
 for(const word of rows){const w=[...word].map(Number),c=Math.max(...w)+1;if(c>k+1)continue;applicable++;
 const freq=Array(c).fill(0);w.forEach(i=>freq[i]++);if(n*(n-1)/2-(c===k+1?Math.min(...freq):0)<=k*n)continue;
 candidates++;if(checkMu(w,n,k))bad++;
 }
 counts.push({k,n,applicable,counting_candidates:candidates,equilateral_free_surplus:bad});
}
assert.deepEqual(counts,read("counts.json"));assert(counts.every(c=>c.equilateral_free_surplus===0));
console.log(JSON.stringify({bands:counts.length,admitted:counts.reduce((a,y)=>a+y.applicable,0),rich:counts.reduce((a,y)=>a+y.counting_candidates,0),surviving:0}));
