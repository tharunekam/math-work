// Run with node verify_affine_incidence.js; deterministic BigInt arithmetic.
function verifyAffineIncidence(){
  let seed=20261205;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const B3=A=>{const seen=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){const s=A[i]+A[j]+A[k];if(seen.has(s))return false;seen.add(s)}return true};
  const uniq=A=>[...new Set(A)];
  const row=n=>{const A=[0n];while(A.length<n){let a=A[A.length-1]+BigInt(1+rand(17));while(!B3([...A,a]))a++;A.push(a)}return A};
  let stats={graphs:0,edges:0,paths:0,endpointChecks:0,matchedReversals:0,weightedGraphs:0,weightedRecords:0,weightedEnergyChecks:0,shapeChecks:0,triangleIdentities:0,multiplierChecks:0};
  function graph(X,Y,T,a,b,c){
    check(B3(T),"target B3");
    const target=new Set(T),adj=X.map(()=>[]),rev=Y.map(()=>[]);
    let e=0;
    for(let i=0;i<X.length;i++)for(let j=0;j<Y.length;j++){const z=a*X[i]+b*Y[j]+c;if(target.has(z)){adj[i].push([j,z]);rev[j].push([i,z]);e++}}
    const u=BigInt(X.length),v=BigInt(Y.length),E=BigInt(e);
    check(E<=8n*(u>v?u:v)||E**3n<=256n*(u*v)**2n,"incidence");
    stats.graphs++;stats.edges+=e;
    for(let i=0;i<X.length;i++){
      const paths=Y.map(()=>[]);
      for(const [j,z1] of adj[i])for(const [k,z2] of rev[j])if(k!==i)for(const [l,z3] of adj[k])if(l!==j)paths[l].push([z1,z2,z3]);
      for(const p of paths){stats.endpointChecks++;stats.paths+=p.length;check(p.length<=2,"endpoint bound");if(p.length===2){check(p[0][1]===p[1][1]&&p[0][0]===p[1][2]&&p[0][2]===p[1][0],"reversal");stats.matchedReversals++}}
    }
    return e;
  }
  function weighted(X,Y,Z,T,a,b,c,k){
    const S=new Set(T),W=new Map();
    for(const y of Y)for(const z of Z){const w=b*y+c*z;W.set(w,(W.get(w)||0n)+1n)}
    let energy=0n,degree2=0n,e=0n,count=0n;
    for(const [w,r] of W){let d=0n;for(const x of X)if(S.has(a*x+w+k))d++;energy+=r*r;degree2+=d*d;e+=d;count+=r*d}
    const n=BigInt(Math.max(X.length,Y.length,Z.length));
    check(energy<=2n*n*n,"weighted pair energy");
    check(degree2<=e+n*(n-1n),"degree energy");
    check(e<=BigInt(W.size)+n*(n-1n)/2n,"edges");
    check(count*count<=5n*n**4n,"weighted bound");
    let direct=0n;for(const x of X)for(const y of Y)for(const z of Z)if(S.has(a*x+b*y+c*z+k))direct++;
    check(direct===count,"weighted direct");
    stats.weightedGraphs++;stats.weightedEnergyChecks+=4;stats.weightedRecords+=Number(count);
  }
  graph([0n,1n,-3n],[0n,4n,3n],[0n,1n,4n],1n,1n,0n);
  for(let t=0;t<160;t++){
    const A=row(7+rand(9)),B=row(5+rand(9)),C=row(5+rand(8));
    let a=BigInt(1+rand(8)),b=BigInt(1+rand(9)),c=BigInt(1+rand(7));
    if(t%2)a=-a;if(t%3)b=-b;if(t%5)c=-c;
    const shift=BigInt(rand(31)-15);
    graph(A,B,C,a,b,shift);
    const X=uniq([...A,...C.map(z=>z-B[0])]),Y=uniq([...B,...C.map(z=>z-A[0])]);
    graph(X,Y,C,1n,1n,0n);
    graph(uniq(A.flatMap(x=>C.map(z=>z-x))),A,C,1n,1n,0n);
    weighted(A,B,C,A,a,b,c,shift);
    weighted(A,A,A,A,1n,-1n,1n,0n);
    const dif=new Map();
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){const d=A[j]-A[i];check(!dif.has(d),"Sidon");dif.set(d,[i,j])}
    const K=12, counts=new Map();
    for(let r=1;r<K;r++)for(let s=1;s<=K-r;s++){
      let ct=0n;
      for(const d of dif.keys()){
        const rd=BigInt(r)*d,sd=BigInt(s)*d,ld=rd+sd;
        if(dif.has(rd)&&dif.has(sd)&&dif.has(ld)){
          ct++;counts.set(d,(counts.get(d)||0)+1);
          const es=[dif.get(rd),dif.get(sd),dif.get(ld)];
          const balance=new Map();
          for(let k=0;k<3;k++){const [i,j]=es[k],sign=k===2?-1:1;balance.set(i,(balance.get(i)||0)+sign);balance.set(j,(balance.get(j)||0)-sign)}
          check([...balance.values()].every(x=>x===0),"triangle balance");
          check(new Set(es.flat()).size===3,"triangle vertices");stats.triangleIdentities++;
        }
      }
      const n=BigInt(A.length);check(ct**3n<=4096n*n**4n,"shape count");stats.shapeChecks++;
    }
    for(const d of dif.keys()){
      let k=0;for(let j=1;j<=K;j++)if(dif.has(BigInt(j)*d))k++;
      const t=Math.max(0,2*k-K);check((counts.get(d)||0)*2>=t*(t-1),"Schur count");stats.multiplierChecks++;
    }
  }
  return stats;
}
console.log(JSON.stringify(verifyAffineIncidence(),null,2));
