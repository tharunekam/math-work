function experiment(){
 const scopes=[{k:1,r:6,starts:[1000,10000,100000]},{k:2,r:8,starts:[2000,20000,200000]},{k:3,r:10,starts:[3000,30000,300000]},{k:4,r:8,starts:[5000,50000,500000]},{k:5,r:4,starts:[5000,50000,500000,1000000]}];
 const abs=x=>x<0n?-x:x, mod=(a,p)=>((a%p)+p)%p;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
 function inv(a,p){let r=p,s=mod(a,p),x=0n,y=1n;while(s){const q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y]}if(r!==1n)throw Error("inverse");return mod(x,p)}
 const gm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], gn=a=>a[0]*a[0]+a[1]*a[1], ga=(a,b)=>[a[0]+b[0],a[1]+b[1]], gs=(a,b)=>[a[0]-b[0],a[1]-b[1]], conj=a=>[a[0],-a[1]];
 function floor(a,b){let q=a/b;if(a%b<0n)q--;return q}
 function round(a,b){return floor(2n*a+b,2n*b)}
 function gdiv(a,b){const z=gm(a,conj(b)),d=gn(b);return [round(z[0],d),round(z[1],d)]}
 function ggcd(a,b){while(gn(b)){[a,b]=[b,gs(a,gm(gdiv(a,b),b))]}return a}
 function sqrt(a){let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));while(true){let y=(x+a/x)/2n;if(y>=x)return x;x=y}}
 function isprime(n){if(n<2)return false;if(n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true}
 function split(start){const a=[];for(let p=start+(1-start%4+4)%4;p<2*start;p+=4)if(isprime(p))a.push(BigInt(p));return a}
 function pow(a,b,p){let x=1n;while(b){if(b&1n)x=x*a%p;a=a*a%p;b>>=1n}return x}
 function root(p){for(let a=2n;a<p;a++){const x=pow(a,(p-1n)/4n,p);if(x*x%p===p-1n)return x}throw Error("root")}
 const HMOD=(1n<<127n)-1n;
 function fp(palette){let s=0n,s2=0n,w=0n;for(const [d,n] of palette){const u=d%HMOD;s=(s+u)%HMOD;s2=(s2+u*u)%HMOD;w=(w+u*BigInt(n))%HMOD}return [s.toString(),s2.toString(),w.toString()]}
 const results=[];
 for(const {k,r,starts} of scopes){
  const m=2**k,labels=[];for(let e=0;e<m;e++)for(let t=2-r;t<=r-2;t+=2)labels.push([e,t]);
  const lists=starts.map(split),res=lists.map(x=>x[0]),q=res.reduce((a,b)=>a*b,1n);
  const w=Array.from({length:m},(_,e)=>{let z=[1n,0n];for(let j=0;j<k;j++)z=gm(z,[1n+q*10n**BigInt(j+1),(e&(1<<j))?q:-q]);return z});
  const W=gn(w[0]);if(!w.every(z=>gn(z)===W&&mod(z[0],q)===1n&&mod(z[1],q)===0n))throw Error("w");
  let P=1n,A=0n,S=0n;
  const blocks=lists.map((ls,b)=>{const ps=ls.slice(1).filter(p=>W%p!==0n).slice(0,labels.length+4);if(ps.length!==labels.length+4)throw Error("prime capacity");return ps.map((p,l)=>{
    const [e,t]=labels[l%labels.length],s=root(p),we=mod(w[e][0]+s*w[e][1],p);
    const z=mod(-s*q*BigInt(t)*inv(we,p),p);
    const a=mod((z-s)*inv(q,p),p),pi=inv(P,p);
    A+=P*mod((a-A)*pi,p);S+=P*mod((s-S)*pi,p);P*=p;
    return {p,e,t,s};
  })});
  if(mod(S*S+1n,P)!==0n)throw Error("CRT root");
  const g=ggcd([P,0n],[S,-1n]);if(gn(g)!==P)throw Error("Gaussian ideal norm");
  let L=sqrt(P);if(L*L<P)L++;
  const uv=ga([A,0n],gm(g,gdiv([10n*L-A,10n*L],g)));
  const z0=[q*uv[0],1n+q*uv[1]],z=w.map(x=>gm(z0,x)),D0=gn(z[0]);
  if(!z.every(a=>a[0]>0n&&a[1]>0n&&a[0]%q===0n&&mod(a[1],q)===1n&&gn(a)===D0)||new Set(z.map(a=>a[0].toString())).size!==m)throw Error("circle");
  const points=[[],[]];
  for(let e=-1;e<m;e++)for(let l=0;l<r;l++){
   const a=e===-1?[0n,0n]:z[e],color=(l+(e>=0?1:0))%2;
   points[color].push({e,l,x:a[0],y:a[1]+q*BigInt(l)});
  }
  const n=(m+1)*r/2;
  if(points[0].length!==n||points[1].length!==n||new Set(points.flat().map(a=>a.x+","+a.y)).size!==2*n)throw Error("balance");
  const hist=new Map(),ch=new Set();let checks=0,extraChecks=0,primitive=0n,pinned=0,maxH=0n;
  const dist=(a,b)=>(a.x-b.x)**2n+(a.y-b.y)**2n;
  for(const a of points.flat()){if(abs(a.x)>maxH)maxH=abs(a.x);if(abs(a.y)>maxH)maxH=abs(a.y)}
  for(const a of points[0])for(const b of points[1]){
   const d=dist(a,b);hist.set(d,(hist.get(d)||0)+1);primitive=gcd(primitive,d);
   if((a.e===-1)===(b.e===-1)){
    for(const p of res){if(d%p)throw Error("reserved coverage");checks++}
   }else{
    const [c,f]=a.e===-1?[a,b]:[b,a],t=f.l-c.l;ch.add(d);
    if(t===0){if(d!==D0)throw Error("pin");pinned++}
    const idx=f.e*(r-1)+(t+r-2)/2;
    for(const block of blocks){const rec=block[idx];if(rec.e!==f.e||rec.t!==t||d%rec.p)throw Error("allocated coverage");checks++}
   }
  }
  for(const block of blocks)for(const {p,e,t} of block){if(gn(ga(z[e],[0n,q*BigInt(t)]))%p)throw Error("allocated prime");extraChecks++}
  if(primitive!==1n||pinned!==m*r||ch.size!==1+m*(r-2))throw Error("palette claim");
  const M=q*P;let ratioPower=0;while(maxH*10n**BigInt(ratioPower+1)<M)ratioPower++;
  const mass=[...res,...blocks.flat().map(x=>x.p)].reduce((s,p)=>s+Math.log(Number(p))/Number(p),0);
  results.push({k,r,starts,m,n,q:q.toString(),periodDigits:M.toString().length,heightDigits:maxH.toString().length,ratioPower,allocated:extraChecks,pairBlockChecks:checks,pairs:n*n,centralTargetPalette:ch.size,pinnedSameRowPairs:pinned,fullPalette:hist.size,primitive:primitive.toString(),maxMultiplicity:Math.max(...hist.values()),fingerprint:fp(hist),weightedMass:mass.toFixed(12),z0:z0.map(String),gaussianModulusNorm:P.toString()});
 }
 return results;
}
console.log(JSON.stringify(experiment(),null,2));
