// Run with node verify_near_affine_incidence.js; all arithmetic BigInt.
function verifyNearAffineIncidence(){
  let seed=20261206;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const abs=x=>x<0n?-x:x;
  const B3=A=>{const seen=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){let s=A[i]+A[j]+A[k];if(seen.has(s))return false;seen.add(s)}return true};
  const row=n=>{const A=[0n];while(A.length<n){let a=A[A.length-1]+BigInt(1+rand(15));while(!B3([...A,a]))a++;A.push(a)}return A};
  let stats={graphs:0,edges:0,localColorChecks:0,reducedPaths:0,endpointChecks:0,signedIdentityChecks:0,collisionChecks:0,markedPairs:0,markedDisjointPairs:0,projectionChecks:0};
  function graph(X,Y,T,a,b,c,W){
    check(B3(X)&&B3(Y)&&B3(T),"B3 inputs");
    let L=1n;while(L**3n<36n*W+6n)L++;
    const adj=X.map(()=>[]),rev=Y.map(()=>[]);
    let e=0n;
    for(let i=0;i<X.length;i++)for(let j=0;j<Y.length;j++){
      const v=a*X[i]+b*Y[j]+c,t=T.find(z=>abs(z-v)<=W);
      if(t!==undefined){adj[i].push([j,t]);rev[j].push([i,t]);e++}
    }
    for(const lists of [adj,rev])for(const l of lists){
      const counts=new Map();for(const [,z] of l)counts.set(z,(counts.get(z)||0n)+1n);
      for(const v of counts.values()){check(v<=L,"local color");stats.localColorChecks++}
    }
    const u=BigInt(X.length),v=BigInt(Y.length);
    check(e<=8n*L*(u>v?u:v)||e**3n<=256n*(6n*W+1n)*L*L*(u*v)**2n,"near incidence bound");
    stats.graphs++;stats.edges+=Number(e);
    for(let i=0;i<X.length;i++){
      const paths=Y.map(()=>[]);
      for(const [j,z1] of adj[i])for(const [k,z2] of rev[j])if(z1!==z2)for(const [l,z3] of adj[k])if(z2!==z3)paths[l].push([z1,z2,z3]);
      for(let j=0;j<paths.length;j++){
        const p=paths[j],labels=new Map(),ordered=new Map();
        check(BigInt(p.length)<=2n*(6n*W+1n)*L*L,"path upper");
        stats.endpointChecks++;stats.reducedPaths+=p.length;
        for(const [z1,z2,z3] of p){
          const s=z1-z2+z3;
          check(abs(s-(a*X[i]+b*Y[j]+c))<=3n*W,"signed identity");stats.signedIdentityChecks++;
          const reduced=[z1<z3?z1:z3,z2,z1<z3?z3:z1].join(",");
          if(labels.has(s)){check(labels.get(s)===reduced,"reduced label");stats.collisionChecks++}
          else labels.set(s,reduced);
          const key=[z1,z2,z3].join(",");ordered.set(key,(ordered.get(key)||0n)+1n);
        }
        for(const n of ordered.values())check(n<=L*L,"color sequence bound");
      }
    }
  }
  const A0=[0n,4n,5n,23n,44n,55n,169n,267n,462n,614n,824n,1056n,1347n,1719n,2074n];
  function marked(A){
    const Q=[[],[],[]];A.forEach((x,i)=>Q[i%3].push(x));const m=BigInt(Math.max(...Q.map(q=>q.length)));
    const S=new Map();
    for(const a of Q[0])for(const b of Q[1])for(const c of Q[2]){const v=a+b+c;check(!S.has(v),"colored unique");S.set(v,[a,b,c])}
    const gaps=new Set();for(const x of S.keys())for(const y of S.keys())if(y>x)gaps.add(y-x);
    for(const t of gaps){
      let shared=0n;const records=[];
      for(const [s,p] of S)if(S.has(s+t)){
        const q=S.get(s+t);stats.markedPairs++;
        if(p.some((x,i)=>x===q[i]))shared++;
        else {records.push([...p,...q]);stats.markedDisjointPairs++}
      }
      check(shared<=6n*m*m,"shared rows");
      for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){
        const seen=new Set();for(const r of records){let key=[r[i],r[j],r[k]].join(",");check(!seen.has(key),"three-slot injection");seen.add(key);stats.projectionChecks++}
      }
    }
  }
  for(let t=0;t<70;t++){
    const A=row(8+rand(8)),B=row(7+rand(8)),C=row(7+rand(8));
    const a=BigInt((t%2?-1:1)*(1+rand(4))),b=BigInt((t%3?-1:1)*(1+rand(5))),c=BigInt(rand(40)-20);
    for(const w of [0n,1n,3n,10n,50n,200n])graph(A,B,C,a,b,c,w);
    if(t<22)marked(A);
  }
  marked(A0);
  return stats;
}
console.log(JSON.stringify(verifyNearAffineIncidence(),null,2));
