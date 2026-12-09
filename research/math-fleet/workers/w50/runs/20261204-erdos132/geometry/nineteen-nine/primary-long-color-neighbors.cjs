'use strict';
/* For diameter segments P,Q, the four cross squares sum to 2D² plus four times the
   squared midpoint distance. Two partners at equality cannot both be the unique
   perpendicular diameter through P's midpoint. */
function longColorNeighbors(n,edges,K=9){const id=Array.from({length:n},()=>[]),pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j]);}
 const D=new Set(edges.map(([a,b])=>id[a][b])),tests=[];for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++){const [a,b]=edges[i],[c,e]=edges[j];if(a===c||a===e||b===c||b===e)continue;const q=[id[a][c],id[b][e],id[a][e],id[b][c]];if(!q.some(v=>D.has(v)))tests.push([i,j,...q]);}
 return dom=>{let from=K;const seen=Array(edges.length).fill(K),top=x=>32-Math.clz32(x);
 for(const [i,j,a,b,c,e]of tests){const xa=top(dom[a]),xb=top(dom[b]),xc=top(dom[c]),xe=top(dom[e]),r=Math.max(xa,xb,xc,xe);
  if(Math.min(xa,xb,xc,xe)<r||!(dom[a]&dom[b])||!(dom[c]&dom[e]))from=Math.min(from,r);
  from=Math.min(from,Math.max(seen[i],r),Math.max(seen[j],r));seen[i]=Math.min(seen[i],r);seen[j]=Math.min(seen[j],r);}
 let changed=false;for(let r=from;r<K;r++){const bit=1<<(r-1),fixed=new Int32Array(n),may=new Int32Array(n);for(let j=0;j<pairs.length;j++)if(dom[j]&bit){const [a,b]=pairs[j];may[a]|=1<<b;may[b]|=1<<a;if(dom[j]===bit){fixed[a]|=1<<b;fixed[b]|=1<<a;}}
  for(const [a,b]of pairs){const common=fixed[a]&fixed[b];if(!common)continue;if(common&(common-1))return {ok:false,rule:'long-color-four-cycle'};
   for(let z=(may[a]&may[b])&~common;z;z&=z-1){const t=z&-z,j=31-Math.clz32(t),k=fixed[a]&t?id[b][j]:fixed[b]&t?id[a][j]:-1;if(k<0)continue;const v=dom[k]&~bit;if(!v)return {ok:false,rule:'long-color-four-cycle'};if(v!==dom[k]){dom[k]=v;changed=true;}}}}
 return {ok:true,changed};};}
module.exports={longColorNeighbors};