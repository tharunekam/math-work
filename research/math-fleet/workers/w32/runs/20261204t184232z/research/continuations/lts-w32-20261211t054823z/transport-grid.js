function experiment(){
const g=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const mod=(a,m)=>(a%m+m)%m;
const pow=(a,b,m)=>{let t=1n;while(b){if(b&1n)t=t*a%m;a=a*a%m;b>>=1n}return t};
const prime=n=>{if(n<2n)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n===p)return true;if(n%p===0n)return false}let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++}for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){if(a%n===0n)continue;let x=pow(a%n,d,n);if(x===1n||x===n-1n)continue;let ok=false;for(let k=1;k<s;k++){x=x*x%n;if(x===n-1n){ok=true;break}}if(!ok)return false}return true};
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], sc=(a,c)=>[a[0]*c,a[1]*c], cj=a=>[a[0],-a[1]], rot=a=>[-a[1],a[0]], norm=a=>a[0]*a[0]+a[1]*a[1], key=a=>a.join(","), ev=(a,t,p)=>mod(a[0]+a[1]*t,p), inv=(a,p)=>{if(mod(a,p)===0n)throw Error("inverse zero");return pow(mod(a,p),p-2n,p)}, assert=(x,m)=>{if(!x)throw Error(m)};
const prod=arr=>arr.reduce((a,b)=>a*b,1n), gp=arr=>arr.reduce(mul,[1n,0n]);
const split=p=>{for(let a=1n;a*a<p;a++)for(let b=1n;b*b<=p-a*a;b++)if(a*a+b*b===p)return [a,b];throw Error("split")};
const crt=(a,m,b,p)=>a+m*mod((b-a)*inv(m,p),p);
const rnd=(a,b)=>a<0n?-rnd(-a,b):(2n*a+b)/(2n*b);
let c=10000000n;while(!prime(c*c+1n))c+=2n;const T=c*c+1n;assert(T<2n**64n,"MR bound"); const seeds=[[[5],[13],2,3],[[5,13],[17,29],2,3],[[5,13],[17,29],4,3],[[5,13,17],[29,37,41],2,3]];
let results=[];
for(const [r0,s0,t,L] of seeds){
const r=r0.map(BigInt),s=s0.map(BigInt),ps=[...r,...s,T],fs=[...r,...s].map(split).concat([[c,1n]]),Q=prod(ps),N=t*L,m=2**ps.length,n=m*N, M=prod(ps.filter(p=>p<=BigInt(N))),B=[],As=[],groups=[],used=new Set();let maxTrials=0;
for(let h=0;h<m;h++){
const inds=(h&(m/2))?s:r,R=prod(inds),f=fs.map((z,i)=>h&(1<<i)?cj(z):z),roots=f.map((z,i)=>mod(-z[0]*inv(z[1],ps[i]),ps[i])),U=gp(f),C=gp(f.filter((_,i)=>inds.includes(ps[i]))),H=gp(f.filter((_,i)=>!inds.includes(ps[i]))),v=mul(U,C);assert(norm(v)===Q*R&&g(v[0],v[1])===1n,"primitive v");
let wreal=0n,mm=1n;for(let i=0;i<ps.length;i++){const p=ps[i];if(inds.includes(p))continue;const th=roots[i],w=mod(-ev(rot(C),th,p)*inv(2n*R*ev(cj(U),th,p),p),p);wreal=crt(wreal,mm,w,p);mm*=p}
const d=mul([wreal,0n],cj(H)),wbase=sub([wreal,0n],mul(H,[rnd(d[0],mm),rnd(d[1],mm)]));
let ell=0n,period=1n;
for(let i=0;i<ps.length-1;i++){const p=ps[i];if(inds.includes(p))continue;let b=0n;for(;b<p;b++){const w=add(wbase,sc(H,b));let ok=true;for(let j=0;j<N;j++){if(ev(add(w,sc(v,M*BigInt(j))),-roots[i],p)===0n){ok=false;break}}if(ok)break}assert(b<p,"nonbuffer lift");ell=crt(ell,period,b,p);period*=p}
let z0,localB,tries=0;
for(;tries<100000;tries++){const w=add(wbase,sc(H,ell+period*BigInt(tries)));z0=sc(w,2n*R);localB=Array.from({length:N},(_,j)=>add(z0,sc(v,2n*R*M*BigInt(j))));if(localB.some(z=>ev(z,roots.at(-1),T)===0n||ev(z,-roots.at(-1),T)===0n||used.has(key(z))))continue;break}
assert(tries<100000,"buffer lift");maxTrials=Math.max(maxTrials,tries);
for(const z of localB){assert(!used.has(key(z)),"B overlap");used.add(key(z));for(let i=0;i<ps.length;i++){const p=ps[i];assert((ev(z,roots[i],p)===0n)===inds.includes(p)&&(ev(z,-roots[i],p)===0n)===inds.includes(p),"exact rational support")}B.push(sc(z,Q))}
let localA=[];for(let j=0;j<t;j++)for(let l=0;l<L;l++){const k=1n+2n*Q*BigInt(l),a=add(sc(add(z0,sc(v,2n*R*M*BigInt(j))),Q),sc(rot(v),k));for(let i=0;i<ps.length;i++){let p=ps[i],th=roots[i];assert(ev(a,th,p)===0n&&ev(a,-th,p)!==0n&&norm(a)%(p*p)===0n,"A squared orientation")}localA.push(a);As.push(a)}
groups.push({h,R,v,z0,A:localA,B:localB.map(z=>sc(z,Q))})
}
assert(new Set(As.map(key)).size===n&&new Set(B.map(key)).size===n,"cardinality");
const bs=new Set(B.map(key));assert(As.every(a=>!bs.has(key(a))),"disjoint");
let palettes=new Map(),actual=new Set(),gcd=0n,minPin=n, maxPinMult=0, supportChecks=0,localEdges=0,localUnion=new Set(),maxR=0n;for(const a of [...As,...B])if(norm(a)>maxR)maxR=norm(a);
for(const group of groups){const local=new Set(),R=group.R;for(let ai=0;ai<N;ai++){const a=group.A[ai],row=new Map();for(let bi=0;bi<n;bi++){let d=norm(sub(a,B[bi]));assert(d%Q===0n,"normalization");d/=Q;actual.add(d);gcd=g(gcd,d);row.set(d,(row.get(d)||0)+1);if(bi>=group.h*N&&bi<(group.h+1)*N){const j=Math.floor(ai/L),l=ai%L,other=bi-group.h*N,formula=R*((2n*Q*R*M*BigInt(j-other))**2n+(1n+2n*Q*BigInt(l))**2n);assert(d===formula,"local norm formula");local.add(d);localUnion.add(d);localEdges++}const S=groups[Math.floor(bi/N)].R;for(const p of ps){assert((d%p===0n)===(S%p===0n),"label support");supportChecks++}}
minPin=Math.min(minPin,row.size);for(const f of row.values())maxPinMult=Math.max(maxPinMult,f)}
assert(local.size===L*N,"local distinctness");let old=palettes.get(String(R));if(old)assert(old.size===local.size&&[...local].every(x=>old.has(x)),"cross-axis transport");else palettes.set(String(R),local);
}
assert(gcd===1n,"primitive");assert(localUnion.size===2*L*N,"support disjoint local palettes");assert(actual.size<=n*n-m*N*N+2*L*N,"complete upper bound");
results.push({primes:ps.map(String),factorBuffer:[String(c),"1"],R:String(prod(r)),S:String(prod(s)),Q:String(Q),stepM:String(M),t,L,N,axes:m,n,palette:actual.size,localUnion:localUnion.size,localEdges,localTransportAxesPerSupport:m/2,localEdgeSaving:localEdges-localUnion.size,upper:n*n-m*N*N+2*L*N,minPin,maxPinMult,supportChecks,normalizedGcd:String(gcd),maxRadiusSquared:String(maxR),subperiod:maxR<Q**4n,radiusRatio:Math.sqrt(Number(maxR))/Number(Q*Q),maxTrials});
}
return results;
}
console.log(JSON.stringify(experiment(),null,2));
