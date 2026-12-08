function coupledErasureSearch(){
 const assert=(x,m)=>{if(!x)throw Error(m)},mod=(x,p)=>(x%p+p)%p,N=z=>z[0]*z[0]+z[1]*z[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=z=>[z[0],-z[1]],prod=a=>a.reduce((x,y)=>x*y,1n);
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
 function inv(a,p){let b=p,x=1n,y=0n;a=mod(a,p);while(b){const q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}assert(a===1n,"inverse");return mod(x,p)}
 function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
 function block(lo,c){const out=[];for(let p=lo;out.length<c;p++)if(p%4===1&&prime(p)){for(let y=2;y*y<p;y+=2){let x=Math.floor(Math.sqrt(p-y*y));if(x%2===1&&x*x+y*y===p){out.push([BigInt(p),BigInt(x),BigInt(y)]);break}}}return out}
 function divExact(z,w){const n=N(w),a=mul(z,conj(w));assert(a[0]%n===0n&&a[1]%n===0n,"Gaussian exact division");return a.map(x=>x/n)}
 function round(x,q){return x<0n?-((-x+q/2n)/q):(x+q/2n)/q}
 function reduce(z,L){const q=N(L),w=mul(z,conj(L)),v=mul(L,w.map(x=>round(x,q)));return [z[0]-v[0],z[1]-v[1]]}
 function prep(P){
  const q=prod(P.map(x=>x[0])),r=P.length,full=(1<<r)-1,ps=P.map(([p,x,y])=>({p,pi:[x,y],I:mod(-x*inv(y,p),p)})),data=[];
  const ev=(z,j,sign)=>mod(z[0]+BigInt(sign)*ps[j].I*z[1],ps[j].p);
  for(let S=0;S<=full;S++){
   let D=[1n,0n],L=[1n,0n],signs=[];
   for(let j=0;j<r;j++){const inside=!!(S&(1<<j)),pi=ps[j].pi;signs.push(inside?-1:1);if(inside)D=mul(D,pi);L=mul(L,inside?conj(pi):pi)}
   assert(N(L)===q,"modulus norm");
   const basis=ps.map(({p,pi},j)=>{const f=signs[j]===1?pi:conj(pi),E=divExact(L,f),c=mod(ev(D,j,signs[j])*inv(ev(E,j,signs[j]),p),p);return E.map(x=>x*c)});
   data.push({S,D,L,nD:N(D),signs,basis})
  }
  return {P,q,r,full,ps,data,ev}
 }
 function points(P,c,rhoN,rhoD){
  const {q,r,data,ev}=P,pts=[];
  for(const {S,D,L,nD,signs,basis} of data){
   let z=[0n,0n];for(let j=0;j<r;j++){const t=c[j][signs[j]===1?0:1];z[0]+=t*basis[j][0];z[1]+=t*basis[j][1]}
   const s=reduce(z,L);if(N(s)*rhoD*rhoD>rhoN*rhoN*nD||N(s)===0n)continue;
   if(Array.from({length:r},(_,j)=>j).some(j=>(S&(1<<j))&&ev(s,j,1)===0n))continue;
   for(let j=0;j<r;j++)assert(ev(s,j,signs[j])===mod(c[j][signs[j]===1?0:1]*ev(D,j,signs[j]),P.ps[j].p),"CRT target");
   const a=mul(s,conj(D)).map(x=>x*(q/nD));assert(N(a)*rhoD*rhoD<=rhoN*rhoN*q*q,"height");
   pts.push({S,s,D,z:a})
  }
  assert(new Set(pts.map(a=>a.z.join(","))).size===pts.length,"unique support points");
  return pts;
 }
 let seed=9427137n;function rnd(p){seed=(seed*6364136223846793005n+1442695040888963407n)&((1n<<64n)-1n);return (seed>>24n)%p}
 function metrics(P,A,B){
  const {r,full,ps,q}=P;let L=new Set(),G=0n,maxnorm=0n,checks=0,coveredMin=null,allOutside=0,intersections=new Set();
  for(const a of [...A,...B])if(N(a.z)>maxnorm)maxnorm=N(a.z);
  assert(new Set([...A,...B].map(a=>a.z.join(","))).size===A.length+B.length,"mixed disjoint");
  for(const a of A)for(const b of B){
   const label=N([a.z[0]-b.z[0],a.z[1]-b.z[1]]);assert(label>0n,"positive distance");
   L.add(label);G=gcd(G,label);const inter=a.S&b.S;intersections.add(inter);
   let mass=0;
   for(let j=0;j<r;j++){const p=ps[j].p,shared=!!(inter&(1<<j));assert(shared?label%p!==0n:label%(p*p)===0n,"ALL outside p squared");if(!shared){allOutside++;mass+=Math.log(Number(p))/Number(p)}checks++}
   if(coveredMin===null||mass<coveredMin)coveredMin=mass;
  }
  const union=A.reduce((m,a)=>m|a.S,0)&B.reduce((m,b)=>m|b.S,0),primitive=union===full;
  assert(ps.every(({p},j)=>(G%p!==0n)===!!(union&(1<<j))),"allocated gcd characterization");
  assert(L.size>=intersections.size,"intersection palette lower");
  return {nA:A.length,nB:B.length,K:L.size,gcd:String(G),primitive,intersectionLabels:intersections.size,coveredMin,checks,allOutside,maxnorm:String(maxnorm),q:String(q),A:A.map(({S,s,D,z})=>({S,s:s.map(String),D:D.map(String),z:z.map(String)})),B:B.map(({S,s,D,z})=>({S,s:s.map(String),D:D.map(String),z:z.map(String)})),palette:[...L].sort((a,b)=>a<b?-1:a>b?1:0).map(String)}
 }
 function search(P,rhoN,rhoD,trials,sym){
  const hist={},best={n:0,sum:0,primitive:false},rho=`${rhoN}/${rhoD}`;let checked=0,totalA=0,totalB=0,nonempty=0,bestPrimitive=null,bestAny=null;
  function evaluate(c){
   const A=points(P,c,rhoN,rhoD),B0=sym?A:points(P,c.map(([x,y])=>[y,x]),rhoN,rhoD);
   const B=B0.map(a=>({...a,s:conj(a.s),D:conj(a.D),z:conj(a.z)}));
   totalA+=A.length;totalB+=B.length;checked++;const n=Math.min(A.length,B.length);hist[n]=(hist[n]||0)+1;if(n>0)nonempty++;
   if(n<1)return;
   // Keep exactly balanced prefix; try all subsets if one side larger by keeping those with the most support coverage.
   const pick=(A,n)=>{if(A.length===n)return A;let out=[],left=A.slice(),mask=0;for(let j=0;j<n;j++){let best=0,bv=-1;for(let i=0;i<left.length;i++){const v=(left[i].S&~mask).toString(2).replace(/0/g,"").length;if(v>bv){bv=v;best=i}}let [a]=left.splice(best,1);out.push(a);mask|=a.S}return out};
   const AA=pick(A,n),BB=pick(B,n);const ua=AA.reduce((m,a)=>m|a.S,0),ub=BB.reduce((m,a)=>m|a.S,0),primitive=(ua&ub)===P.full;
   const candidate={c:c.map(x=>x.map(String)),...metrics(P,AA,BB)};
   if(sym)assert(candidate.K>=n,"diagonal support labels");
   if(!bestAny||n>bestAny.nA||n===bestAny.nA&&candidate.K<bestAny.K)bestAny=candidate;
   if(primitive&&(!bestPrimitive||n>bestPrimitive.nA||n===bestPrimitive.nA&&candidate.K<bestPrimitive.K))bestPrimitive=candidate;
  }
  for(let i=0;i<trials;i++){const c=P.ps.map(({p})=>{const a=rnd(p);return [a,sym?a:rnd(p)]});evaluate(c)}
  return {rho,trials,mode:sym?"symmetric":"asymmetric",hist,totalA,totalB,nonempty,bestAny,bestPrimitive}
 }
 const cases=[];
 for(const [blocks,rhoN,rhoD,trials,sym] of [
  [[[5,2],[101,2],[1009,2]],49n,100n,1600,true],
  [[[5,2],[101,2],[1009,2],[10009,2]],2n,5n,2200,true],
  [[[5,2],[101,2],[1009,2],[10009,2]],1n,10n,3500,true],
  [[[5,2],[101,2],[1009,2]],49n,100n,2400,false],
  [[[5,2],[101,2],[1009,2],[10009,2]],49n,100n,2600,false]
 ]){const P=prep(blocks.flatMap(([lo,c])=>block(lo,c)));cases.push({blocks,primes:P.P.map(x=>x.map(String)),q:String(P.q),...search(P,rhoN,rhoD,trials,sym)})}
 return {kind:"exact target-coupled CRT representatives; research only",seed:"9427137",cases}
}
console.log(JSON.stringify(coupledErasureSearch(),null,2));
