'use strict';
function mod(x,p){ return (x%p+p)%p; }
function inverse(x,p){ for(let i=1;i<p;i++) if(mod(x*i,p)===1) return i; throw Error('nonunit'); }
function rank(A,p){
  const T=A.map(r=>r.map(x=>mod(x,p)));
  let row=0;
  for(let col=0; col<(T[0]||[]).length && row<T.length; col++){
    let j=row; while(j<T.length && !T[j][col]) j++;
    if(j===T.length) continue;
    [T[row],T[j]]=[T[j],T[row]];
    const u=inverse(T[row][col],p);
    for(let i=row+1;i<T.length;i++){
      const f=mod(T[i][col]*u,p);
      if(!f) continue;
      for(let t=col;t<T[i].length;t++) T[i][t]=mod(T[i][t]-f*T[row][t],p);
    }
    row++;
  }
  return row;
}
function bitcount(x){ let s=0;while(x){x&=x-1;s++;}return s; }
function graph(n,g,d){ const M=Array.from({length:n},()=>Array(n).fill(0));
  let t=0;for(let i=0;i<n;i++){M[i][i]=(d>>i)&1;for(let j=0;j<i;j++)M[i][j]=M[j][i]=(g>>t++)&1;}
  return M;
}
const stats={graphDiagonals:0,complementedPivots:0,pivots:0,rankIdentities:0,
  residualPairs:0,isotropicEqualWeightDiagonalPairs:0,repeatedTraces:0,
  plantedPivots:0,twoResidueIntervals:0,isotropicCosetSamples:0};
function check(M,S,p){
  const h=S.length, t=inverse(mod(h-1,p),p);
  const W=Array.from({length:M.length},(_,i)=>i).filter(i=>!S.includes(i));
  const X=W.map(i=>S.reduce((v,j,a)=>v+(M[i][j]<<a),0));
  const wt=X.map(bitcount);
  const H=W.map((i,a)=>W.map((j,b)=>mod(M[i][j]+bitcount(X[a]&X[b])-t*wt[a]*wt[b],p)));
  if(rank(M,p)!==h+rank(H,p))throw Error('pivot ranks');
  stats.rankIdentities++;
  for(let a=0;a<W.length;a++)for(let b=0;b<a;b++){
    stats.residualPairs++;
    if(wt[a]!==wt[b] || M[W[a]][W[a]]!==M[W[b]][W[b]] ||
       mod(H[a][a]+H[b][b]-2*H[a][b],p)!==0)continue;
    stats.isotropicEqualWeightDiagonalPairs++;
    if(mod(wt[a]-bitcount(X[a]&X[b])-M[W[a]][W[b]]+M[W[a]][W[a]],p)!==0)throw Error('residue');
    if(X[a]===X[b]){
      if(M[W[a]][W[b]]!==M[W[a]][W[a]])throw Error('trace multiplicity');
      stats.repeatedTraces++;
    }
  }
}
for(let n=2;n<=5;n++)for(let g=0;g<(1<<(n*(n-1)/2));g++)for(let d=0;d<(1<<n);d++){
  stats.graphDiagonals++;
  const orig=graph(n,g,d);
  for(const p of [3,5,7,11]){
    for(let comp=0;comp<2;comp++){ const M=comp?orig.map(r=>r.map(x=>1-x)):orig;
      let best=[];
      for(let mask=1;mask<(1<<n);mask++){
        const h=bitcount(mask);if(h<=Math.max(1,best.length)||mod(h-1,p)===0)continue;
        const S=Array.from({length:n},(_,i)=>i).filter(i=>(mask>>i)&1);
        if(S.every(i=>S.every(j=>M[i][j]===(i===j?0:1))))best=S;
      }
      if(best.length){stats.pivots++;stats.complementedPivots+=comp;check(M,best,p);}
    }
  }
}
let seed=0x12b29ec3;function next(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
for(const p of [3,5,7,11,13])for(let h=2;h<=23;h++)if((h-1)%p)for(let sample=0;sample<6;sample++){
  const n=h+8;const M=Array.from({length:n},()=>Array(n).fill(0));
  for(let i=0;i<n;i++)for(let j=0;j<=i;j++)M[i][j]=M[j][i]=i<h&&j<h?Number(i!==j):next()>>>31;
  check(M,Array.from({length:h},(_,i)=>i),p);stats.plantedPivots++;
}
for(const p of [3,5,7,11,13,17,19,23,29,31,37,41])for(let h=1;h<=512;h++)for(const alpha of [0,1]){
  let n=0;for(let d=1;d<=Math.floor(h/2);d++)if(mod(d+alpha,p)<=1)n++;
  if(n>Math.floor(h/p)+2)throw Error('distance count');
  stats.twoResidueIntervals++;
}
for(const p of [3,5,7,11,13])for(let m=1;m<=4;m++)for(let s=0;s<1200;s++){
  const z=Array.from({length:2*m},()=>next()%p);
  const u=z.map((x,i)=>i<m?mod(x+next()%p,p):x);
  const v=z.map((x,i)=>i<m?mod(x+next()%p,p):x);
  const B=(x,y)=>mod(x.slice(0,m).reduce((sum,t,i)=>sum+t*y[i+m]+x[i+m]*y[i],0),p);
  if(B(u,u)===B(v,v)){
    if(B(u,v)!==B(u,u))throw Error('isotropic coset');
    stats.isotropicCosetSamples++;
  }
}
console.log(JSON.stringify(stats,null,2));
