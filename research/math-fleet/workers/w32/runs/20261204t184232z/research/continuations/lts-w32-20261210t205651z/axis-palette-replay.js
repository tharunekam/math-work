// Exact reflected-pair progression replay.
function axisReplay(data){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b,sub=(a,b)=>a.map((x,i)=>x-b[i]),ck=(x,m)=>{if(!x)throw Error(m)};
 let stats={cases:0,profiles:0,actualProfileLabels:0,profilePairComparisons:0,unequalPerpendicularSquares:0,equalPerpendicularSquares:0,equalPerpendicularCompatibleResidues:0,equalPerpendicularNonconjugatePairs:0,actualScalarPairTests:0,actualSharedLabelsAcrossProfiles:0,actualEqualScalarPairs:0};
 for(let c of data.results){let U=[[1n,0n]];for(let f of c.factors.map(f=>f.map(BigInt)))U=U.flatMap(z=>[mul(z,f),mul(z,conj(f))]);
  let T=BigInt(c.T),Q=BigInt(c.Q),q=1n+T*T,W=Q*q,m=U.length;
  const A=(h,x)=>mul(U[h],[q*x,q*q]),B=(g,y,sg)=>mul(U[g],[(q-2n)*y,q*q+BigInt(sg)*2n*T*y]);
  // Canonical unordered coordinate pair at its pin axis: reflected duplicates
  // can arrive from either the initial triple or its conjugate companion.
  const canonical=new Map();
  for(const [h,p,r] of c.witness){let u=B(p[0],BigInt(p[1]),p[2]),v=B(r[0],BigInt(r[1]),r[2]);canonical.set(h+"/"+[u.toString(),v.toString()].sort().join("/"),[h,p,r]);}
  const profiles=[...canonical.values()].map(([h,p,r])=>{
   let u=B(p[0],BigInt(p[1]),p[2]),v=B(r[0],BigInt(r[1]),r[2]),Z=mul(u,conj(U[h])),Z2=mul(v,conj(U[h]));
   let a=Z[0],d=Z[1]-Q*q*q,ds=d*d, xs=c.scalarsA[h].map(BigInt);
   ck(Z2[0]===a&&(Z2[1]-Q*q*q)**2n===ds,"same reflected profile");
   let labels=new Set();for(let x of xs){let L=norm(sub(A(h,x),u));ck(Q*L===(W*x-a)**2n+ds,"scaled norm");labels.add(L)}
   stats.actualProfileLabels+=labels.size;return {h,a,ds,xs,labels};
  });stats.profiles+=profiles.length;
  for(let i=0;i<profiles.length;i++)for(let j=i+1;j<profiles.length;j++){
   let X=profiles[i],Y=profiles[j],delta=Y.ds-X.ds;stats.profilePairComparisons++;
   if(delta===0n){stats.equalPerpendicularSquares++;if(X.h!==m-1-Y.h)stats.equalPerpendicularNonconjugatePairs++;let z1=W*X.xs[0]-X.a,z2=W*Y.xs[0]-Y.a,M=W*Q;ck(X.xs.every(x=>(x-X.xs[0])%Q===0n)&&Y.xs.every(x=>(x-Y.xs[0])%Q===0n),"scalar residue");if((z1-z2)%M===0n||(z1+z2)%M===0n)stats.equalPerpendicularCompatibleResidues++;}
   else stats.unequalPerpendicularSquares++;
   let shared=0;for(let z of X.labels)if(Y.labels.has(z))shared++;stats.actualSharedLabelsAcrossProfiles+=shared;
   for(let x of X.xs)for(let y of Y.xs){let a=W*x-X.a,b=W*y-Y.a;let eq=a*a+X.ds===b*b+Y.ds;ck(eq===((a-b)*(a+b)===delta),"difference factor equality");stats.actualScalarPairTests++;if(eq)stats.actualEqualScalarPairs++;}
  }stats.cases++;
 }return stats;
}
const fs=require('fs');console.log(JSON.stringify(axisReplay({results:['cross-angle-reflection.json','bundle-reflection.json'].flatMap(n=>JSON.parse(fs.readFileSync(__dirname+'/'+n,'utf8')).results)}),null,2));
