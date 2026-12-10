const fs=require('fs');
const input=JSON.parse(fs.readFileSync(__dirname+'/../lts-w32-20261210t195352z/subperiod-coupling.json','utf8'));
function experiment(input) {
 const abs=x=>x<0n?-x:x, gcd=(x,y)=>{x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x}, norm=([a,b])=>a*a+b*b, mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b], prod=a=>a.reduce(mul,[1n,0n]), scale=(a,k)=>a.map(x=>x*k), check=(v,m)=>{if(!v)throw Error(m)}, key=a=>a.join(","),max=(a,b)=>a>b?a:b;
 const rows=[];
 for(const c of input.results) for(const variant of [0,1]){
  const seed=input.seeds[c.seedIndex], F=seed.factors.map(a=>a.map(BigInt)), ps=F.map(norm), Q=ps.reduce((a,b)=>a*b,1n), S=Q*Q, T0=BigInt(seed.T0), m=c.m,s=c.s,ud=seed.xy.map(([x,y])=>[BigInt(x)+BigInt(y),BigInt(x)-BigInt(y)]),C=ud[0][0]**2n+T0*T0*ud[0][1]**2n;
  check(ud.every(([u,d])=>u*u+T0*T0*d*d===C&&u&&d),"seed");
  const U=Array.from({length:m},(_,h)=>prod(F.map((f,i)=>h&(1<<i)?f:conj(f))));
  const K=Array.from({length:2*s},(_,i)=>1n+S*BigInt(variant&&i>=s?-(i-s+1):i)), L=K.slice(0,s);
  let t=BigInt(c.t),T,q,X,Y,tries=0;
  if(variant)t=1n+2n*S*(t/(4n*S));
  while(true){
   T=T0*t;q=1n+T*T;tries++;
   X=ud.map(([u,d])=>K.map(k=>k*(t*u+d)/2n));Y=ud.map(([u,d])=>L.map(k=>k*(t*u-d)/2n));
   if(X.every(a=>new Set(a).size===a.length&&a.every(x=>gcd(x,q)===1n))&&Y.every(a=>new Set(a).size===a.length&&a.every(y=>gcd(y,q)===1n&&gcd(y*y+16n,q)===1n)))break;
   t+=2n*S;check(tries<5000,"search limit");
  }
  const A=[],B=[],W=Q*q;
  for(let h=0;h<m;h++){
   for(const x of X[h]){check(mul([x,1n],conj(U[h])).every(a=>a%Q===0n)&&ps.every(p=>(x*x+1n)%(p*p)!==0n),"pin orientation");A.push(scale(mul(U[h],[x,q]),q))}
   for(const y of Y[h]){check(mul([y,1n],conj(U[h])).every(a=>a%Q===0n)&&ps.every(p=>(y*y+1n)%(p*p)!==0n),"target orientation");for(const sign of [1n,-1n]) B.push(mul(U[h],[(q-2n)*y,q*q+sign*2n*T*y]))}
  }
  const n0=A.length,corner=prod([...F.map(f=>mul(conj(f),conj(f))),mul([1n,-T],[1n,-T])]);
  A.push(corner);B.push(scale(conj(corner),-1n));check(new Set([...A,...B].map(key)).size===A.length+B.length,"disjoint");
  const D=new Set(),core=new Set(),local=new Set(),common=new Set(),chosen=new Set(),angles=new Map(),coeff=new Set();let G=0n,R=0n,checks=0,localChecks=0,maxRow=0;
  for(const a of [...A,...B])R=max(R,norm(a));
  for(let h=0;h<m;h++)for(let g=0;g<m;g++)if(h!==g){let [r,i]=mul(U[h],conj(U[g]));check(i!==0n,"imaginary");if(!angles.has(r))angles.set(r,[h,g,i]);}
  check(angles.size===(3**F.length-1)/2,"angle count");
  for(const [r,[h,g,i]] of angles)for(let j=0;j<s;j++){let a=K[0]*ud[h][0]/2n,b=L[j]*ud[g][0]/2n;coeff.add(key([2n*T0**8n*(Q-r),2n*T0**6n*i*(b-a)]));chosen.add(norm([A[h*2*s][0]-B[g*2*s+2*j][0],A[h*2*s][1]-B[g*2*s+2*j][1]]));}
  for(let i=0;i<A.length;i++){let row=new Map();for(let j=0;j<B.length;j++){
   const a=A[i],b=B[j],d=norm([a[0]-b[0],a[1]-b[1]]);check(d>0n,"positive");D.add(d);G=gcd(G,d);row.set(d,(row.get(d)||0)+1);checks++;
   if(i<n0&&j<n0){check(d%W===0n&&gcd(d/W,W)===1n,"core exact valuation");core.add(d);let h=Math.floor(i/(2*s)),g=Math.floor(j/(2*s));if(h===g){local.add(d);localChecks++;const k=i%(2*s),l=Math.floor((j%(2*s))/2),x=X[h][k],y=Y[g][l];check(d===W*((x+y)**2n+T*T*(x-y)**2n),"local identity");if(k===l){check(d===W*t*t*C*L[l]**2n,"common witness");common.add(d)}}}
  }maxRow=Math.max(maxRow,...row.values())}
  const replay=new Set();let rg=0n;for(const a of A)for(const b of B){const d=norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1]);replay.add(d);rg=gcd(rg,d)}
  check(replay.size===D.size&&rg===G&&[...replay].every(d=>D.has(d)),"dot replay");
  check(coeff.size===angles.size*s&&common.size===s,"certificate");
  rows.push({seedIndex:c.seedIndex,variant,n:A.length,s,m,K:D.size,controlK:c.K,coreK:core.size,localK:local.size,commonLabels:common.size,angleClasses:angles.size,coefficientClasses:coeff.size,chosenActualLabels:chosen.size,subperiod:R<W**4n,primitive:String(G),checks,localChecks,maxRow,tries,t:String(t),Q:String(Q),q:String(q),radiusSquared:String(R),ks:K.map(String)});
 }
 return rows;
}
console.log(JSON.stringify(experiment(input),null,2));
