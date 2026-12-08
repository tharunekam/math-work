function replayJoint(scopes) {
 const assert=(x,m)=>{if(!x)throw Error(m)},mod=(x,p)=>(x%p+p)%p, norm=z=>z[0]*z[0]+z[1]*z[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a}
 function pow(a,e,p){let v=1n;a=mod(a,p);for(;e>0n;e>>=1n,a=a*a%p)if(e&1n)v=v*a%p;return v}
 const product=xs=>xs.reduce((a,b)=>a*b,1n);
 function combinations(k,d){const out=[];for(let mask=0;mask<(1<<k);mask++){const J=[];for(let i=0;i<k;i++)if(mask&(1<<i))J.push(i);if(J.length===d)out.push(J)}return out}
 function prepare(s){
  const {h,k,L,t}=s,early=s.early.map(P=>P.map(x=>x.map(BigInt))),terminal=s.terminal.map(P=>P.map(x=>x.map(BigInt))),all=early.flat().concat(terminal.flat()),q=product(all.map(x=>x[0])),fac=new Map(all.map(([p,x,y])=>[p,[x,y]])),words=[[],[]];
  for(let g=0;g<h*h;g++)for(let e=0;e<L;e++)for(let color=0;color<2;color++){
   const S=new Map(),T=[];
   for(let j=0;j<early.length;j++){const P=early[j];for(let r=0;r<2;r++){
    const [p]=P[(color?2*(g%(L/2))+r:e+r)%L];S.set(p,color?(Math.floor(e/2**(2*j+r))%2?-1:1):-1)
   }}
   for(let j=0;j<k;j++){const c=(Math.floor(g/h)+j*(g%h))%h;const Tj=terminal[j].slice(c*t,(c+1)*t).map(x=>x[0]);T.push(Tj);for(const p of Tj)S.set(p,color?-1:1)}
   // Independent coordinate product, never dividing q by the denominator norm.
   let z=[1n,0n],D=[1n,0n],F=[1n,0n];
   for(const [p,x,y] of all){const s=S.get(p);if(s===undefined)z=mul(z,[p,0n]);else{z=mul(z,[x,-BigInt(s)*y]);D=mul(D,[x,BigInt(s)*y]);if(early.some(P=>P.some(a=>a[0]===p)))F=mul(F,[x,BigInt(s)*y])}}
   assert(mul(z,D).join(",")===q+",0","direct division identity");if(color)z=[-z[1],z[0]];
   words[color].push({g,e,S,T,z,D,F})
  }
  return {A:words[0],B:words[1],fac,q}
 }
 function checkScope(s,forceJoint=false){
  const {A,B,fac,q}=prepare(s),{h,k,L}=s,d=k-1,Js=combinations(k,d),n=A.length;
  let u=BigInt(s.u),forcedJoint=null;
  const root=p=>{const[x,y]=fac.get(p);return mod(-x*pow(y,p-2n,p),p)};
  if(forceJoint){
   const a=A[0],b=B[h*L],J=Js[0],primes=J.flatMap(j=>b.T[j]);assert(primes.every(p=>!a.S.has(p)),"force disjoint support");
   const congruences=[];let v=0n,M=1n;
   for(const p of primes){const I=root(p),ev=z=>mod(z[0]+I*z[1],p),r=mod(I*ev(a.D)*pow(ev(b.D),p-2n,p),p);assert(r!==0n,"nonzero residue");v+=M*mod((r-v)*pow(M,p-2n,p),p);M*=p;congruences.push([String(p),String(r)])}
   u=v;if(u%2n===0n)u+=M;while(gcd(u,q)!==1n)u+=2n*M;
   assert(congruences.every(([p,r])=>u%BigInt(p)===BigInt(r)),"CRT solve");
   forcedJoint={aGroup:a.g,bGroup:b.g,aWord:a.e,bWord:b.e,J,modulus:String(M),congruences,u:String(u)};
  }
  const labels=new Set(),joint=new Map(),single=new Map(),groupCollisions=new Map();
  let G=0n,bad=0,pairs=0,checks=0,maxPin=0,actualJoint=0,algebraChecks=0;
  assert(new Set([...A.map(a=>a.z.map(x=>u*x).join(",")),...B.map(b=>b.z.join(","))]).size===2*n,"distinct");
  for(let ai=0;ai<n;ai++){
   const a=A[ai],v=a.z.map(x=>u*x),hist=new Map();
   for(let bi=0;bi<n;bi++){
    const b=B[bi],w=b.z,L0=norm(v)+norm(w)-2n*(v[0]*w[0]+v[1]*w[1]);labels.add(L0);G=gcd(G,L0);pairs++;
    const E=[];
    for(let j=0;j<k;j++){
     let allErased=true;
     for(const p of b.T[j]){
      if(a.S.has(p)){assert(L0%p!==0n,"shared terminal");allErased=false}
      else{
       const yes=L0%(p*p)===0n;
       // Direct test via the quotient of the original physical difference by p in the split field.
       const I=root(p),ar=mod(a.D[0]+I*a.D[1],p),br=mod(b.D[0]+I*b.D[1],p);
       assert(yes===(mod(ar+I*u*br,p)===0n),"erasure");checks++;
       if(!yes)allErased=false;else{const key=[a.g,bi,p].join("/");single.set(key,(single.get(key)||0)+1)}
      }
     }if(allErased)E.push(j)
    }
    let isBad=E.length>=d;if(isBad)bad++;
    for(const J of Js)if(J.every(j=>E.includes(j))){
      const key=[a.g,bi,J.join(",")].join("/");
      if(joint.has(key)){
       const a1=A[joint.get(key)],diff=[a.F[0]-a1.F[0],a.F[1]-a1.F[1]],M=product(J.flatMap(j=>b.T[j]));
       assert(norm(diff)%M===0n,"joint norm divisibility");algebraChecks++;
       assert(norm(diff)>=M&&norm(diff)<=4n*BigInt(s.R2),"impossible repeated joint erasure")
      }joint.set(key,ai);actualJoint++;
    }
    const old=hist.get(L0)||[];for(const row of old)assert(row.g===b.g||(row.bad&&isBad),"real collision group");old.push({g:b.g,bad:isBad});hist.set(L0,old)
   }
   maxPin=Math.max(maxPin,...[...hist.values()].map(x=>x.length))
  }
  assert(2*labels.size*n>=n*n-bad&&bad<=n*(h*h-1)*Js.length,"palette lower bound");
  if(!forceJoint){assert(labels.size===s.K&&String(G)===s.gcd&&bad===s.bad&&maxPin===s.maxPin&&pairs===s.pairCount&&checks===s.checks,"receipt match")}
  else assert(actualJoint>=1&&bad>=1,"nonvacuous all-block erasure");
  return {h,k,L,n,u:String(u),K:labels.size,gcd:String(G),pairs,checks,bad,maxPin,actualJoint,maxSingleFiber:Math.max(0,...single.values()),maxJointFiber:joint.size?1:0,forcedJoint,algebraChecks}
 }
 return {kind:"independent exact replay; research only",scopes:scopes.map(s=>checkScope(s)).concat(checkScope(scopes[0],true))}
}
const fs=require('fs');console.log(JSON.stringify(replayJoint(JSON.parse(fs.readFileSync(process.argv[2]||'joint-erasure.json','utf8')).scopes),null,2));
