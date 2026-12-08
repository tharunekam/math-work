'use strict';
function exceptionalHexagonalSeeds() {
 const out=[];
 for(const sy of [1n,-1n]) {
  const P=[[1,1],[-1,1],[-2,0],[-1,-1],[1,-1]].map(q=>q.map(x=>3n*BigInt(x))),seed=[-9n,sy];
  const dist=(p,q)=>(p[0]-q[0])**2n+3n*(p[1]-q[1])**2n;
  const L=[...new Set(P.flatMap((v,i)=>P.slice(0,i).map(p=>dist(v,p))).concat(P.map(p=>dist(p,seed))))];if(L.length!==8||L.includes(0n))throw Error('distinct real palette');
  const e=P[1].map((v,i)=>v-P[0][i]),f=P[2].map((v,i)=>v-P[0][i]),d=6n*(e[0]*f[1]-e[1]*f[0]),scale=q=>q.map(v=>v*d),pins=P.map(scale),palette=L.map(v=>v*d*d),points=[];
  for(const a of L)for(const b of L)for(const c of L){const A=a-b,B=a-c,x=3n*(f[1]*A-e[1]*B),y=e[0]*B-f[0]*A,q=[x,y];
   if(dist(q,pins[0])!==a*d*d||!pins.every(p=>palette.includes(dist(q,p))))continue;points.push(q);}
  const all=[...pins,...points],edge=all.map((x,i)=>all.slice(0,i).map(y=>palette.indexOf(dist(x,y))));
  if(new Set(all.map(q=>q.join(','))).size!==all.length)throw Error('repeated exact site');
  const counts=Array(8).fill(0);for(let i=0;i<5;i++)for(const j of edge[i])counts[j]++;
  const nBySize={},maxSecond={},minRare={},examples=[];
  function visit(v,start,h){if(v.length>=17){if(h.some(k=>!k))throw Error('unrealized color in large configuration');
    const sorted=h.slice().sort((a,b)=>a-b),n=v.length;
    nBySize[n]=(nBySize[n]||0)+1;maxSecond[n]=Math.max(maxSecond[n]||0,sorted[1]);minRare[n]=Math.min(minRare[n]??8,h.filter(x=>x>0&&x<=n).length);
    if(sorted[1]>n)examples.push({v,h});}
   for(let i=start;i<all.length;i++){if(v.length+all.length-i<17)break;const h2=h.slice();let ok=true;
    for(const j of v){const f=edge[i][j];if(f<0){ok=false;break;}h2[f]++;}
    if(ok)visit([...v,i],i+1,h2);
   }
  }
  visit([0,1,2,3,4],5,counts);
  out.push({seed:seed.map(String),scale:'3',positiveSquares:L.map(String),extraCandidates:points.length,nBySize,maxSecond,minRare,examples});
 }
 return out;
}
module.exports={exceptionalHexagonalSeeds};
if(require.main===module)console.log(JSON.stringify(exceptionalHexagonalSeeds(),null,2));