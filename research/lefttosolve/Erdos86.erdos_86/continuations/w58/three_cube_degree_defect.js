"use strict";
const assert=require("node:assert/strict");
function geometry(n){
  const N=2**n,at=Array.from({length:N},()=>Array(n)),faces=[];
  let e=0;
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!((x>>i)&1))at[x][i]=at[x^(1<<i)][i]=e++;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)
    if(!(x&((1<<i)|(1<<j))))faces.push([at[x][i],at[x][j],at[x^(1<<j)][i],at[x^(1<<i)][j]]);
  return {at,faces};
}
const {at,faces}=geometry(3);
let free=0,minSlack=Infinity,equalities=0;
const types=new Set,tight=new Set;
for(let mask=0;mask<4096;mask++){
  const bit=e=>(mask>>e)&1;
  const F=[0,0,0,0,0],N=[0,0,0,0];
  for(const face of faces)F[face.reduce((s,e)=>s+bit(e),0)]++;
  if(F[4])continue;
  for(const row of at)N[row.reduce((s,e)=>s+bit(e),0)]++;
  const delta=14*F[1]+28*F[2]-5*N[1]+2*N[2]-6*N[3];
  assert.ok(delta>=0);free++;minSlack=Math.min(minSlack,delta);
  const key=[F.slice(0,4),N].map(v=>v.join(",")).join("|");
  types.add(key);if(!delta){equalities++;tight.add(key);}
}
let averagedIdentities=0,degreePairReadbacks=0;
const choose=(n,k)=>k<0||n<k?0:k===0?1:k===1?n:k===2?n*(n-1)/2:n*(n-1)*(n-2)/6;
for(let n=3;n<=100;n++)for(let D=0;D<=n;D++){
  const counts=[0,1,2,3].map(k=>choose(D,k)*choose(n-D,3-k));
  const q=6*(5*counts[1]-2*counts[2]+6*counts[3]);
  assert.equal(q,D*(3*n*n+3*(3*D-2*n)**2-9*(n+D)+12));
  assert.equal(2*counts[2]+6*counts[3],(n-2)*D*(D-1));
  averagedIdentities++;degreePairReadbacks++;
}
process.stdout.write(JSON.stringify({freeMasks:free,degreeFaceTypes:types.size,minSlack,
  tightMasks:equalities,tightTypes:[...tight].sort(),averagedIdentities,degreePairReadbacks},null,2)+"\n");
