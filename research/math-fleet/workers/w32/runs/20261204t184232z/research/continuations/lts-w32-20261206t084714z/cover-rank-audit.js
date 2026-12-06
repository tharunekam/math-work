const fs=require('fs');
const rankAudit=function rankAudit(prior,current){
 const mod=(x,p)=>(x%p+p)%p, slots=bl=>bl.flatMap(p=>{let s=1;while(s*s%p!==p-1)s++;return [[p,s],[p,-s]]}), row=(z,S)=>S.map(([p,s])=>mod(z[0]+s*z[1],p));
 const features=x=>Array.from({length:2**x.length},(_,m)=>x.reduce((v,a,j)=>m&(1<<j)?v*BigInt(a):v,1n));
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
 const primitive=v=>{let g=v.reduce(gcd,0n);return g?v.map(x=>x/g):v};
 function exactRank(rows){let basis=[],indices=[];for(let i=0;i<rows.length;i++){let v=rows[i].slice();for(let {j,w} of basis){if(v[j]!==0n){let a=w[j],b=v[j];v=primitive(v.map((x,k)=>a*x-b*w[k]))}}let j=v.findIndex(x=>x!==0n);if(j>=0){basis.push({j,w:primitive(v)});indices.push(i)}}return {rank:basis.length,indices}}
 function modRank(rows){let p=1000003n,r=0,M=rows.map(v=>v.map(x=>(x%p+p)%p));let pow=(x,k)=>{let v=1n;while(k){if(k&1n)v=v*x%p;x=x*x%p;k>>=1n}return v};for(let j=0;j<M[0].length&&r<M.length;j++){let i=M.findIndex((v,k)=>k>=r&&v[j]!==0n);if(i<0)continue;[M[r],M[i]]=[M[i],M[r]];let u=pow(M[r][j],p-2n);for(let k=r+1;k<M.length;k++){let a=M[k][j]*u%p;if(a)for(let l=j;l<M[k].length;l++)M[k][l]=(M[k][l]-a*M[r][l]+p*p)%p}r++}return r}
 const rows=[...prior.map(s=>({type:"prior",n:s.n,blocks:s.blocks,A:s.A,B:s.B})),...current.flatMap(s=>["fixed","flexible"].map(type=>({type,n:s.n,blocks:s.blocks,A:s[type].A,B:s[type].B})))];
 let results=[],tests=0,fullRank=0,independentRankAgreement=0,featureChecks=0,seed=123;
 for(let x of rows){let blocks=[];for(let bl of x.blocks){let S=slots(bl),a=x.A.map(z=>row(z,S)),b=x.B.map(z=>row(z,S)),U=a.map(features),V=b.map(features),ra=exactRank(U),rb=exactRank(V);if(modRank(U)!==ra.rank||modRank(V)!==rb.rank)throw Error("modular rank discrepancy");independentRankAgreement+=2;
  let basis=ra.indices.map(i=>a[i]),cover=(X,y)=>X.every(z=>z.some((v,j)=>v===y[j]));
  let candidate=[...b,...a];for(let i=0;i<512;i++){let y=S.map(([p])=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%p});candidate.push(y)}
  for(let y of candidate){let truth=cover(a,y),test=cover(basis,y);if(truth!==test)throw Error("basis cover mismatch");if(ra.rank===2**S.length&&truth)throw Error("full rank cover");tests++}
  if(x.type!=="prior"){if(!b.every(y=>cover(a,y))||ra.rank+rb.rank>2**S.length)throw Error("orthogonality");for(let z of basis)for(let y of rb.indices.map(i=>b[i])){let m=features(y),sum=m.reduce((acc,v,k)=>acc+v*features(z)[m.length-1-k]*(BigInt(S.length- k.toString(2).replace(/0/g,"").length)%2n?-1n:1n),0n);if(sum!==0n)throw Error("feature pairing");featureChecks++}}
  fullRank+=Number(ra.rank===2**S.length);blocks.push({primes:bl,dimension:2**S.length,rankA:ra.rank,rankB:rb.rank,basisA:ra.indices,basisB:rb.indices,rankSum:ra.rank+rb.rank,fullRankObstruction:ra.rank===2**S.length})
 }results.push({type:x.type,n:x.n,blocks})}
 return {results,tests,fullRank,independentRankAgreement,featureChecks}
};
console.log(JSON.stringify(rankAudit(JSON.parse(fs.readFileSync(process.argv[2],'utf8')),JSON.parse(fs.readFileSync(process.argv[3],'utf8')).results),null,2));
