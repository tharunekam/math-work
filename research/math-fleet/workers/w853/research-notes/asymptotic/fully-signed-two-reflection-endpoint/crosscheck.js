'use strict';
function run(math){
 const fact=k=>{let t=1n;for(let i=2n;i<=BigInt(k);i++)t*=i;return t;},bin=(n,a)=>fact(n)/(fact(a)*fact(n-a));
 const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c;};
 function norm(a){const d=a.length-1;return a.reduce((s,v,i)=>s+fact(i)*fact(d-i)*v*v,0n);}
 let covarianceMatrices=0,markedBlocks=0,entireDegrees=0;
 for(let n=3;n<=8;n++)for(let trial=0;trial<3;trial++){
  const g=Array.from({length:n-1},(_,i)=>[BigInt((i*i+trial*3+i)%5-2),BigInt((2*i+trial*i*i+trial)%7-3)]);
  g.push(g.reduce(([a,b],[x,y])=>[a-x,b-y],[0n,0n]));
  const K=g.map(([a,b])=>g.map(([c,d])=>a*c+b*d)),limit=9,G=math.markedMoments(K,limit),p=[];
  for(let l=1;l<=limit;l++)p[l]=Array.from({length:l+1},(_,a)=>g.reduce((s,[x,y])=>s+bin(l,a)*x**BigInt(a)*y**BigInt(l-a),0n));
  let pair=[1n];
  for(let t=0;t*2<=limit;t++){if(norm(pair)!==G.pair[t])throw Error('pair');
   for(let l=3;l+2*t<=limit;l++){if(norm(mul(pair,p[l]))!==G.mom[l][t])throw Error('marked');markedBlocks++;}
   pair=mul(pair,p[2]);}
  const e=[[1n]];
  for(const [x,y]of g)for(let k=e.length;k>=1;k--){const z=mul(e[k-1],[y,x]);e[k]=e[k]?e[k].map((v,i)=>v+z[i]):z;}
  const J=100n,all=math.degreeBounds(K,J,n);
  for(let k=1;k<=n;k++){const lhs=BigInt(n)**BigInt(k)*fact(n-k)*norm(e[k])*10n**12n;
   if(lhs>BigInt(all[k-1])*facN()*J**BigInt(k))throw Error('entire degree');entireDegrees++;}
  function facN(){return fact(n);}covarianceMatrices++;}
 return {covarianceMatrices,markedBlocks,entireDegrees};
}
module.exports={run};