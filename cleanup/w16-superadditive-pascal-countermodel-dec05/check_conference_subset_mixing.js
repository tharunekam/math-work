const replay = (function replay(){
 let graphs=0, subsets=0, excessCases=0, colorChecks=0, exactSaturationGraphs=0, greedySteps=0, minSlack=null;
 const assert=(b)=>{if(!b)throw Error("failed exact assertion")};
 const sq=x=>x*x;
 function test(a,sets){
  const n=a.length,q=a.map(r=>r.reduce((s,v)=>s+v,0)),Q=q.reduce((s,v)=>s+sq(v),0);
  let T=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let c=0;for(let w=0;w<n;w++)if(w!==i&&w!==j&&a[i][w]===a[i][j]&&a[j][w]===a[i][j])c++;T=Math.max(T,c)}
  const s=4*T+5-n;assert(s>=0);assert(3*Q<=n*(n-1)*s);graphs++;if(s===0)exactSaturationGraphs++;
  function inspect(S){
   const m=S.length,L=a.map(r=>S.reduce((z,i)=>z+r[i],0)),N=L.reduce((z,v)=>z+sq(v),0),z=S.reduce((z,i)=>z+L[i],0);
   const B=n*m-m*m+s*m*(m-1),E=N-B,cap=4*sq(m-1)*m*Q;
   if(E>0){assert(sq(E)<=cap);excessCases++;const slack=cap-sq(E);minSlack=minSlack===null?slack:Math.min(slack,minSlack)}
   assert(sq(z)<=m*N);
   if(s===0)assert(N===n*m-m*m);
   for(const sign of [-1,1]){
    const deg=S.map(i=>S.reduce((v,j)=>v+Number(a[i][j]===sign),0));
    const d=Math.max(...deg),loss=m-1-2*d;
    assert(m*loss<=-sign*z);if(loss>0)assert(m*sq(loss)<=N);
    colorChecks++;
   }subsets++;
  }
  for(const S of sets)inspect(S);
  for(const sign of [-1,1]){
   let S=Array.from({length:n},(_,i)=>i),pins=[];
   while(S.length){let best=S[0],d=-1;for(const i of S){let dd=S.filter(j=>a[i][j]===sign).length;if(dd>d){d=dd;best=i}}
    const before=S.length;S=S.filter(j=>a[best][j]===sign);assert(S.length===d);assert(pins.every(i=>a[i][best]===sign));pins.push(best);greedySteps++;
    if(s===0){const loss=before-1-2*d;if(loss>0)assert(sq(loss)<=n-before)}
   }
  }
 }
 for(let n=3;n<=6;n++){
  const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
  const sets=Array.from({length:(1<<n)-1},(_,k)=>Array.from({length:n},(_,i)=>i).filter(i=>((k+1)>>i)&1));
  for(let mask=0;mask<(1<<pairs.length);mask++){
   let a=Array.from({length:n},()=>Array(n).fill(0));pairs.forEach(([i,j],k)=>a[i][j]=a[j][i]=((mask>>k)&1)?1:-1);test(a,sets);
  }
 }
 let seed=104729;
 for(const p of [5,13,17,29,37,41,53,61,73,89,97]){
  const residues=new Set(Array.from({length:p-1},(_,i)=>((i+1)*(i+1))%p));
  for(let cut=0;cut<=2;cut++){
   const n=p-cut;if(n<3)continue;const a=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:residues.has((i-j+p)%p)?1:-1));
   const sets=[];for(let m=1;m<=n;m++){sets.push(Array.from({length:m},(_,i)=>i));for(let j=0;j<4;j++){let perm=Array.from({length:n},(_,i)=>i);for(let k=n-1;k>0;k--){seed=(seed*48271)%2147483647;let l=seed%(k+1);[perm[k],perm[l]]=[perm[l],perm[k]]}sets.push(perm.slice(0,m))}}
   test(a,sets);
  }
 }
 return {graphs,subsets,excessCases,colorChecks,exactSaturationGraphs,greedySteps,minSlack,failedAssertions:0};
});
console.log(JSON.stringify(replay(),null,2));
