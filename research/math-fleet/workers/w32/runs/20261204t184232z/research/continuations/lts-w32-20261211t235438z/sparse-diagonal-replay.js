function replay(r){
const results=[];for(const z of r.results){const ps=z.ps,g=ps.length,Q=ps.reduce((p,a)=>p*BigInt(a),1n),w=ps.map(p=>Q/BigInt(p));const A=z.A??Array.from({length:2**g},(_,i)=>i),B=z.B??A;const PA=new Map(),PB=new Map();let minorityMask=0;for(let i=1;i<g;i+=2)minorityMask|=1<<i;for(const [M,L] of [[PA,A],[PB,B]])for(const a of L){let b=a&minorityMask;M.set(b,(M.get(b)||0)+1)}
const amax=Math.max(...PA.values()),bmax=Math.max(...PB.values()),fiberBound=Math.ceil(amax/2)+Math.ceil(bmax/2)-1;
const labels=new Map(),pairs=new Map();for(const a of A)for(const b of B){let u=0n,v=0n;for(let i=0;i<g;i++){const x=BigInt((a>>i)&1),y=BigInt((b>>i)&1);if(i%2===0){u+=w[i]*(2n*x-1n);v+=w[i]*(1n-2n*y)}else{u+=w[i]*(1n-2n*y);v+=w[i]*(2n*x-1n)}}const us=u*u,vs=v*v,D=(us+vs)/2n,k=us.toString()+":"+vs.toString(),s=D.toString();pairs.set(k,(pairs.get(k)||0)+1);labels.set(s,(labels.get(s)||0)+1)}
const maxPair=Math.max(...pairs.values()),maxLabel=Math.max(...labels.values());const densityBound=Math.ceil(A.length*B.length/2**(g+1));
if(labels.size!==z.actual.K||maxPair>4||maxLabel>2**(g+1)||labels.size<densityBound||labels.size<fiberBound)throw Error("replay mismatch");
results.push({g,n:A.length,K:labels.size,distinctSquarePairs:pairs.size,maxSquarePairFiber:maxPair,maxDistanceFiber:maxLabel,densityBound,minorityFiberSizes:[amax,bmax],minorityFiberBound:fiberBound,edges:A.length*B.length})}return results}
const r=require('./ap-diagonal-results.json');console.log(JSON.stringify(replay(r),null,2));
