'use strict';
const {unfold,permutations}=require('./short-pin-extensions.js');
function canonical(w){
 const D=unfold(w),n=D.length,k=Math.max(...w)+1;
 const idx=a=>{const p=[...new Set(a)].sort(),m=new Map(p.map((v,i)=>[v,i]));return a.map(v=>m.get(v));};
 let V=Array(n).fill(0),C=Array(k).fill(0);
 for(let z=0;z<n+k;z++){
  const vv=V.map((a,i)=>a+'|'+D[i].flatMap((v,j)=>v<0?[]:[C[v]*n+V[j]]).sort((a,b)=>a-b).join(',')),E=Array.from({length:k},()=>[]);
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)E[D[i][j]].push(Math.min(V[i],V[j])*n+Math.max(V[i],V[j]));
  const cc=C.map((a,c)=>a+'|'+E[c].sort((a,b)=>a-b).join(',')),W=idx(vv),K=idx(cc);
  if(Math.max(...W)===Math.max(...V)&&Math.max(...K)===Math.max(...C)){V=W;break;}
  V=W;C=K;
 }
 const G=Array.from({length:1+Math.max(...V)},(_,i)=>permutations(V.map((v,k)=>v===i?k:-1).filter(v=>v>=0)));
 let best='';
 function dfs(t,p){if(t<G.length){for(const v of G[t])dfs(t+1,[...p,...v]);return;}
  const a=Array(k).fill(-1);let q=0,s='';for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const h=D[p[i]][p[j]];if(a[h]<0)a[h]=q++;s+=a[h];}if(!best||s<best)best=s;}
 dfs(0,[]);return best;
}
module.exports={canonical};
