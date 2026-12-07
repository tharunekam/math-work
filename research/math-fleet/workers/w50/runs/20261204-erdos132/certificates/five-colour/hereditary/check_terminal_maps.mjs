import { readFileSync } from "node:fs";
const [bankPath,outPath]=process.argv.slice(2);
const {models,excludedSeven}=JSON.parse(readFileSync(bankPath));
const traces=JSON.parse(readFileSync(outPath));
function edge(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;}
function mapping(packed,n){
  const a=Array.from({length:n},(_,i)=>Math.floor(packed/16**i)%16);
  if(new Set(a).size!==n||a.some(j=>j>=n))throw Error("invalid permutation");
  return a;
}
let checked=0, edges=0;
for(const r of traces){
  const n=r.n,previous=Object.fromEntries(models[n-1]),positive=Object.fromEntries(models[n]);
  for(const [id,newWord,signed,original,siteCode,hueCode] of r.embeddings){
    let q=newWord;
    const big=[];
    for(let i=0;i<n-1;i++){
      for(let j=i+1;j<n-1;j++)big.push(previous[id][edge(n-1,i,j)]);
      big.push(q%5);q=Math.floor(q/5);
    }
    if(q)throw Error("spoke overflow");
    const s=mapping(siteCode,n),h=mapping(hueCode,5),chart=signed?excludedSeven[original]:positive[original];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      if(h[chart[edge(n,i,j)]]!==big[edge(n,s[i],s[j])])throw Error("label mismatch "+[n,id,newWord,original,i,j]);
      edges++;
    }
    checked++;
  }
}
if(checked!==5020)throw Error("wrong terminal count");
console.log(JSON.stringify({checked,edges}));
