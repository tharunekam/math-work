function unitQuotientExperiment() {
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], cj=([a,b])=>[a,-b], N=([a,b])=>a*a+b*b, sub=([a,b],[c,d])=>[a-c,b-d], mod=(a,p)=>(a%p+p)%p;
 const ok=(v,m)=>{if(!v)throw Error(m)};
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
 function inv(a,p){let x=1n,y=0n,b=p;a=mod(a,p);while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}ok(a===1n,"inv");return mod(x,p)}
 function fourthBound(Q){let a=0n,b=1n;while(b**4n<Q)b*=2n;while(b-a>1n){let c=(a+b)/2n;if(c**4n<Q)a=c;else b=c}return b}
 function run(F,L){
  F=F.map(z=>z.map(BigInt));const P=F.map(N),Q=P.reduce((a,b)=>a*b,1n),m=2**P.length,H=fourthBound(Q);
  const U=Array.from({length:m},(_,h)=>F.reduce((a,f,j)=>mul(a,h&(1<<j)?cj(f):f),[1n,0n]));
  const roots=U.map(([a,b])=>mod(-b*inv(a,Q),Q));
  const localT=U.map((u,h)=>P.map((p,j)=>{let f=h&(1<<j)?cj(F[j]):F[j];return mod(-f[0]*inv(f[1],p),p)}));
  // Independently reconstruct r by CRT using individual split roots.
  const crt=localT.map(t=>mod(t.reduce((a,v,j)=>{let d=Q/P[j];return a-v*d*inv(d,P[j])},0n),Q));
  ok(crt.every((x,h)=>x===roots[h]),"CRT replay");
  const B=(h,k)=>mul(U[h],[roots[h]+Q*k,-1n]);
  const A=(h,k)=>mul(U[h],[roots[h]+Q*k,1n]);
  function quotient(z){ok(z.every(x=>x%Q===0n),"B/Q integer");return z.map(x=>x/Q)}
  const isunit=z=>gcd(N(quotient(z)),Q)===1n;
  let ks=[],attempts=0;
  for(let h=0;h<m;h++){
   let k=0n;for(;k<H&&k<10000n;k++){attempts++;if(Array.from({length:L},(_,j)=>isunit(B(h,k+BigInt(j+1)))).every(Boolean))break}
   if(k>=H||k>=10000n)return {F,P,Q,L,H,failed_axis:h,attempts};
   ks.push(k);
  }
  function count(shifts,unit){
   const a=[],b=[];for(let h=0;h<m;h++)for(let j=1;j<=L;j++){
    let k=shifts[h]+BigInt(j);a.push({h,j,z:A(h,k)});b.push({h,j,z:B(h,k)});
   }
   ok(new Set([...a,...b].map(v=>v.z.join(","))).size===2*m*L,"distinct");
   let K=new Set(),gcdAll=0n,maxR=0n,local=new Map(),support=new Set(),fiberMax=0,collisions=0,residueChecks=0,divisorChecks=0;
   for(const v of [...a,...b])if(N(v.z)>maxR)maxR=N(v.z);
   for(const bb of b){
    const z=quotient(bb.z),res=new Map(),perAxis=new Map();
    if(unit)ok(gcd(N(z),Q)===1n,"unit");
    for(const aa of a){
     const n=N(sub(aa.z,bb.z));ok(n>0n&&n%Q===0n,"norm / Q");let d=n/Q;
     // independent expansion via dot product, then local Gaussian quotient.
     ok(n===N(aa.z)+N(bb.z)-2n*(aa.z[0]*bb.z[0]+aa.z[1]*bb.z[1]),"dot");
     let k=shifts[aa.h]+BigInt(aa.j),w=sub([roots[aa.h]+Q*k,1n],mul(cj(U[aa.h]),z));ok(N(w)===d,"quotient norm");
     K.add(d);gcdAll=gcd(gcdAll,d);let mask=0;
     for(let j=0;j<P.length;j++){let p=P[j],t=localT[aa.h][j],u=cj(U[aa.h]);let value=mod(2n*t*(u[0]+u[1]*t)*(z[0]+z[1]*t),p);ok(mod(d,p)===value,"actual residue");if(d%p===0n)mask|=1<<j;residueChecks++}
     support.add(mask);
     if(unit)ok(mask===0,"empty support");
     if(aa.h===bb.h){ok(d===Q*Q*BigInt(aa.j-bb.j)**2n+4n,"transport");let set=local.get(d)||new Set();set.add(aa.h);local.set(d,set)}
     let r=d%Q;if(perAxis.has(aa.h))ok(perAxis.get(aa.h)===r,"row residue");else{perAxis.set(aa.h,r);let hs=res.get(r)||[];hs.push(aa.h);res.set(r,hs)}
    }
    if(unit)for(const hs of res.values()){
      fiberMax=Math.max(fiberMax,hs.length);
      if(Q>1024n)ok(hs.length<=4,"Plotkin");
      for(let i=0;i<hs.length;i++)for(let j=0;j<i;j++){let M=1n,E=1n,D=[1n,0n];for(let k=0;k<P.length;k++){if((hs[i]^hs[j])&(1<<k)){E*=P[k];D=mul(D,hs[i]&(1<<k)?cj(F[k]):F[k])}else M*=P[k]}ok(D[1]!==0n&&2n*D[1]%M===0n&&M*M<=4n*E,"collision budget");collisions++;divisorChecks++}
    }
   }
   ok(gcdAll===1n,"primitive normalized");
   ok(local.size===L&&[...local.values()].every(v=>v.size===m),"all local labels");
   if(unit&&Q>1024n)ok(K.size>=Math.ceil(m/4)*Math.ceil(L/2),"palette floor");
   return {K:K.size,gcd:gcdAll,rawRadiusSquared:maxR,subperiod:maxR<Q**4n,local:local.size,support:[...support].sort((a,b)=>a-b),fiberMax,collisions,residueChecks,divisorChecks,edges:a.length*b.length};
  }
  return {F,P,Q,L,H,n:m*L,attempts,shifts:ks,constructed:count(ks,true),control:count(Array(m).fill(0n),false)};
 }
 const Fs=[[[2,3],[4,1]],[[2,3],[4,1],[5,2]],[[2,3],[4,1],[5,2],[10,1]],[[2,3],[4,1],[5,2],[10,1],[20,1]],[[2,3],[4,1],[5,2],[10,1],[20,1],[40,1]],[[5,2],[10,1],[20,1],[40,1]]];
 return Fs.flatMap(F=>[2,4,8].map(L=>run(F,L)));
}
console.log(JSON.stringify(unitQuotientExperiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
