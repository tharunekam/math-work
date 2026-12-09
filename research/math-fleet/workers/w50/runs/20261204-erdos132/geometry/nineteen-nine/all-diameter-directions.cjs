'use strict';
/* Every pair of different oriented diameter segments either crosses or shares an endpoint.
   Its determinant sign is therefore determined by cyclic order of the strictly convex pins. */
function allDiameterDirections(n,edges,K=9,allAnchors=false){
 const idx=Array.from({length:n},()=>Array(n).fill(-1));let e=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)idx[i][j]=idx[j][i]=e++;
 const ori=(a,b,c)=>a===c||b===c?0:((c-a+n)%n>(b-a+n)%n?1:-1);
 const cross=(u,v)=>ori(u[0],u[1],v[1])||-ori(u[0],u[1],v[0]);
 const dotTerms=(a,b,c,d)=>[[idx[b][c],1],[idx[a][d],1],[idx[b][d],-1],[idx[a][c],-1]];
 const seen=new Set(),rows=[];
 const anchors=allAnchors?Array.from({length:n},(_,i)=>Array.from({length:n-i-1},(_,k)=>[i,i+k+1])).flat():edges;
 for(const u of anchors){
  const D=edges.filter(v=>!(u[0]===v[0]&&u[1]===v[1])&&ori(...u,v[0])*ori(...u,v[1])<=0&&ori(...v,u[0])*ori(...v,u[1])<=0).map(v=>cross(u,v)>0?v:[v[1],v[0]]);
  for(let a=0;a<D.length;a++)for(let b=a+1;b<D.length;b++){
   const s=cross(D[a],D[b]);if(!s)throw Error('parallel diameter axes');
   const terms=new Map();for(const [t,j]of dotTerms(...u,...D[a]))if(t>=0)terms.set(t,(terms.get(t)||0)+s*j);
   for(const [t,j]of dotTerms(...u,...D[b]))if(t>=0)terms.set(t,(terms.get(t)||0)-s*j);
   const h=[...terms].filter(t=>t[1]).sort((p,q)=>p[0]-q[0]),key=h.join('|');if(!seen.has(key)){seen.add(key);rows.push(h);}
  }
 }
 const max=Array.from({length:1<<K},(_,m)=>32-Math.clz32(m)),min=Array.from({length:1<<K},(_,m)=>32-Math.clz32(m&-m));
 const upper=new Int8Array(K),ranks=new Int8Array(12);function step(d){
  let changed=false;for(const row of rows){
   upper.fill(0);let t=0;for(const [e,c]of row){const r=c>0?max[d[e]]:min[d[e]];ranks[t++]=r;for(let k=0;k<r;k++)upper[k]+=c;}
   let possible=false;for(let k=0;k<K;k++)if(upper[k]>0){possible=true;break;}if(!possible)return {ok:false,rule:'all-diameter-angle-order'};
   for(let j=0;j<row.length;j++){const [e,c]=row[j],mask=d[e];if(!(mask&(mask-1)))continue;const end=ranks[j];
    let kept=0;for(let v=mask;v;v&=v-1){const bit=v&-v,r=min[bit];for(let k=0;k<K;k++)if(upper[k]+c*((k<r?1:0)-(k<end?1:0))>0){kept|=bit;break;}}
    if(!kept)return {ok:false,rule:'all-diameter-angle-domain'};if(kept!==mask){d[e]=kept;changed=true;}
   }
  }return {ok:true,changed};
 }
 step.rowCount=rows.length;step.forms=rows;return step;
}
module.exports={allDiameterDirections};