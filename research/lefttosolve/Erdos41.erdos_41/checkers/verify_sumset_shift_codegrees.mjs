const X=[100,290,-115,-7,87,-86,-46,-91,0].map(BigInt);
const Z=[2,6,4,3,5,-5,-1,-2,0].map(BigInt);
const F=[651,532,650,0,267,606,698,456,212,324].map(BigInt);
const recs=[[[0,0],[1,7]],[[1,2],[4,4]],[[3,3],[0,2]],[[4,5],[8,8]],[[6,6],[3,5]],[[7,8],[6,6]]];
function pairs(A){const out=[];for(let i=0;i<A.length;i++)for(let j=0;j<=i;j++)out.push([i,j]);return out;}
function gap(A){return new Set(pairs(A).filter(([i,j])=>i>j).map(([i,j])=>A[i]>A[j]?A[i]-A[j]:A[j]-A[i]));}
function sums(A){return new Set(pairs(A).map(([i,j])=>A[i]+A[j]));}
function triples(A){
  const S=new Set();for(let i=0;i<A.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const s=A[i]+A[j]+A[k];if(S.has(s))throw Error('B3 failure');S.add(s);}
  return S.size;
}
function nHits(S,d){let v=0;for(const a of S)v+=Number(S.has(a+d));return v;}
function audit(A,d){
  const n=A.length,tri=triples(A),S=sums(A),D=gap(A),cor=new Map();
  const U=[...S];for(let j=0;j<U.length;j++)for(let i=0;i<j;i++){
    let delta=U[j]-U[i];if(delta<0n)delta=-delta;cor.set(delta,1+(cor.get(delta)||0));
  }
  let max=0,dCount=0;
  for(const [e,r] of cor){
    if(D.has(e)){if(r!==n)throw Error('native autocorrelation');dCount++;}
    else {if(3*r>2*n+1)throw Error('non-native budget');max=Math.max(max,r);}
  }
  if(dCount!==D.size||D.has(d)||nHits(S,d)!==Math.floor((2*n+1)/3))throw Error('not sharp');
  return {n,d:String(d),triples:tri,allNative:dCount,allDifferences:cor.size,nonnativeMaximum:max,target:nHits(S,d)};
}
function main(){
  if(new Set(Z).size!==Z.length)throw Error('noninjective direction');
  triples(X);
  const pairSum=(v,I)=>v[I[0]]+v[I[1]];
  for(const [I,J] of recs)if(pairSum(X,I)-pairSum(X,J)!==1n||pairSum(Z,I)!==pairSum(Z,J))throw Error('bad rows');
  const E=new Set();const p=pairs(X);
  for(const I of p)for(const J of p)if(pairSum(Z,I)===pairSum(Z,J)&&pairSum(X,I)>pairSum(X,J))
    E.add(pairSum(X,I)-pairSum(X,J));
  const fGaps=gap(F);if([...E].some(x=>fGaps.has(2n*x)))throw Error('bad exceptional seed');
  const bills=[];
  for(const d of [1n,2n]){
    let A=d===1n?[]:F.slice();if(A.length)bills.push(audit(A,d));
    for(let stage=1;stage<=4;stage++){
      const top=A.reduce((u,v)=>v>u?v:u,0n);
      const t=10000n*(top+1000n),base=100n*t+1000n;
      const sites=X.map((x,i)=>d*x+t*Z[i]+base);
      A=A.concat(sites);const D=gap(A);
      if([...E].some(x=>D.has(d*x)))throw Error('bad induction invariant');
      bills.push(audit(A,d));
    }
  }
  return {direction:Z.map(String),base:X.map(String),exceptionalSeed:F.map(String),
    halfCoefficientDefects:[...E].map(Number).sort((a,b)=>a-b),stages:bills};
}
if(typeof process!=='undefined'&&process.argv)console.log(JSON.stringify(main(),null,2));