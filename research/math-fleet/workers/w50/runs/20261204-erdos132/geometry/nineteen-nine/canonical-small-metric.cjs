'use strict';
function canonicalMetric(word,n){
 const A=Array.from({length:n},()=>Array(n).fill(-1));let h=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)A[i][j]=A[j][i]=Number(word[h++]);
 const q=1+Math.max(...A.flat()),classify=s=>{const keys=[...new Set(s)].sort(),m=new Map(keys.map((v,i)=>[v,i]));return s.map(v=>m.get(v));};
 function refine(P,C){for(;;){
  const p=P.map((v,i)=>v+'|'+A[i].flatMap((c,j)=>c<0?[]:[C[c]+','+P[j]]).sort().join(';'));
  const c=C.map((v,k)=>v+'|'+P.map((a,i)=>a+':'+A[i].flatMap((t,j)=>t===k?[P[j]]:[]).sort().join(',')).sort().join(';'));
  const X=classify(p),Y=classify(c),stable=new Set(X).size===new Set(P).size&&new Set(Y).size===new Set(C).size;
  P=X;C=Y;if(stable)return [P,C];}}
 let best=null,nodes=0;
 function rec(P,C){
  nodes++;[P,C]=refine(P,C);const cells=new Map();for(let i=0;i<n;i++){let g=cells.get(P[i]);if(!g){g=[];cells.set(P[i],g);}g.push(i);}
  const choices=[...cells.entries()].filter(([c,g])=>g.length>1).sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);
  if(choices.length){for(const i of choices[0][1]){const next=P.slice();next[i]=n+1;rec(next,C);}return;}
  const seq=Array.from({length:n},(_,i)=>i).sort((i,j)=>P[i]-P[j]),map=new Map(),out=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const v=A[seq[i]][seq[j]];if(!map.has(v))map.set(v,map.size);out.push(map.get(v));}
  const key=out.join('');if(best===null||key<best)best=key;
 }rec(Array(n).fill(0),Array(q).fill(0));return best;
}
module.exports={canonicalMetric};
