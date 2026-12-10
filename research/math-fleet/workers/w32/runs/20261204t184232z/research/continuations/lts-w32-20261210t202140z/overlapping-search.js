const fs=require('fs');
const input=JSON.parse(fs.readFileSync(__dirname+'/../lts-w32-20261210t195352z/subperiod-coupling.json','utf8'));
function search(input){
 const abs=x=>x<0n?-x:x,gcd=(x,y)=>{x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x},mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b,conj=([a,b])=>[a,-b],max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b,prod=a=>a.reduce(mul,[1n,0n]),check=(v,m)=>{if(!v)throw Error(m)};
 const out=[];
 for(const c of input.results.filter(c=>c.s!==5))for(const divisor of [1n,10n,100n,1000n]){
  const seed=input.seeds[c.seedIndex],F=seed.factors.map(a=>a.map(BigInt)),Q=F.map(norm).reduce((a,b)=>a*b,1n),S=Q*Q,T0=BigInt(seed.T0),m=c.m,s=c.s,ud=seed.xy.map(([x,y])=>[BigInt(x)+BigInt(y),BigInt(x)-BigInt(y)]),C=ud[0][0]**2n+T0*T0*ud[0][1]**2n,ks=Array.from({length:2*s},(_,i)=>1n+S*BigInt(i)),ls=ks.slice(0,s),U=Array.from({length:m},(_,h)=>prod(F.map((f,i)=>h&(1<<i)?f:conj(f))));
  let Um=ud.reduce((a,[u])=>max(a,abs(u)),0n),target=Q*ks[2*s-1]*Um/(2n*T0*T0*divisor),t=1n+2n*S*(target/(2n*S)),q,T,X,Y,tries=0;
  while(true){T=T0*t;q=1n+T*T;tries++;X=ud.map(([u,d])=>ks.map(k=>k*(t*u+d)/2n));Y=ud.map(([u,d])=>ls.map(k=>k*(t*u-d)/2n));if(X.every(a=>new Set(a).size===a.length&&a.every(x=>gcd(x,q)===1n))&&Y.every(a=>new Set(a).size===a.length&&a.every(y=>gcd(y,q)===1n&&gcd(y*y+16n,q)===1n)))break;t+=2n*S;check(tries<5000,"search limit")}
  let A=[],B=[],M=0n,W=Q*q;
  for(let h=0;h<m;h++){let [a,b]=U[h];for(const x of X[h]){M=max(M,abs(x));A.push([q*(a*x-b*q),q*(b*x+a*q)])}for(const y of Y[h]){M=max(M,abs(y));for(const sign of [1n,-1n])B.push([a*(q-2n)*y-b*(q*q+sign*2n*T*y),b*(q-2n)*y+a*(q*q+sign*2n*T*y)])}}
  let n0=A.length,z=prod([mul(U[0],U[0]),mul([1n,-T],[1n,-T])]);A.push(z);B.push([-z[0],z[1]]);check(new Set([...A,...B].map(a=>a.join(","))).size===A.length+B.length,"disjoint");
  const Glabels=new Set(),map=new Map(),ranges=new Map(),common=new Set(),crossBin=new Set();let G=0n,R=0n,total=0,local=0,core=0,err=8n*Q*q**3n*M+4n*Q*q*q*M*M;
  for(const a of [...A,...B])R=max(R,norm(a));
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
   let a=A[i],b=B[j],L=norm([a[0]-b[0],a[1]-b[1]]);check(L>0n,"zero");Glabels.add(L);G=gcd(G,L);total++;
   if(i<n0&&j<n0){core++;check(L%W===0n&&gcd(L/W,W)===1n,"core valuation");let h=Math.floor(i/(2*s)),g=Math.floor(j/(2*s)),r=U[h][0]*U[g][0]+U[h][1]*U[g][1];check(abs(L-2n*(Q-r)*q**4n)<=err,"error");if(map.has(L)&&map.get(L)!==r)crossBin.add(L);else if(!map.has(L))map.set(L,r);if(!ranges.has(r))ranges.set(r,[L,L]);else {let z=ranges.get(r);z[0]=min(z[0],L);z[1]=max(z[1],L)}
    if(h===g){local++;let k=i%(2*s),l=Math.floor((j%(2*s))/2);check(L===W*((X[h][k]+Y[g][l])**2n+T*T*(X[h][k]-Y[g][l])**2n),"local");if(k===l){check(L===W*t*t*C*ls[l]**2n,"common label");common.add(L)}}
   }
  }
  let rangesList=[...ranges.values()],overlap=0;for(let i=0;i<rangesList.length;i++)for(let j=i+1;j<rangesList.length;j++)if(max(rangesList[i][0],rangesList[j][0])<=min(rangesList[i][1],rangesList[j][1]))overlap++;
  let normalized=false,nr=R;
  if([1n,2n,4n].includes(G)){
   const mod=(x,m)=>(x%m+m)%m,ox=G===2n?mod(z[0]+z[1],2n):G===4n?mod(z[0],2n):0n,oy=G===4n?mod(z[1],2n):0n;
   const N=([x,y])=>{x-=ox;y-=oy;if(G===2n){check((x+y)%2n===0n&&(y-x)%2n===0n,"integral Gaussian");return [(x+y)/2n,(y-x)/2n]}if(G===4n){check(x%2n===0n&&y%2n===0n,"integral half");return [x/2n,y/2n]}return[x,y]};
   const AA=A.map(N),BB=B.map(N),replay=new Set();nr=0n;let ng=0n;for(const p of [...AA,...BB])nr=max(nr,norm(p));
   for(const a of AA)for(const b of BB){let L=norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1]);replay.add(L);ng=gcd(ng,L)}
   check(ng===1n&&replay.size===Glabels.size&&[...replay].every(L=>Glabels.has(G*L)),"normalized replay");normalized=true;
  }
  out.push({seedIndex:c.seedIndex,s,m,n:A.length,targetRatio:"1/"+String(divisor),K:Glabels.size,controlK:c.K,commonLabels:common.size,rawG:String(G),normalized,subperiod:nr<W**4n,rawSubperiod:R<W**4n,angleClasses:ranges.size,rangeOverlapPairs:overlap,actualCrossBinLabels:crossBin.size,etaIntegerFloor:String(err/q**4n),total,core,local,tries,t:String(t),q:String(q),maxScalar:String(M),radiusSquared:String(nr)});
 }
 return out;
}
console.log(JSON.stringify(search(input),null,2));
