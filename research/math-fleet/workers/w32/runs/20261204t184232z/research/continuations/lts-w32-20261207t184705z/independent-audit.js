function audit(scan, crt) {
const make=(w,h,r,split)=>{let A=[],B=[];for(let i=0;i<w;i++)for(let j=0;j<h;j++)for(let k=0;k<r;k++)((split==="checker"?(i+j)%2:i>=w/2)?B:A).push([i,j,k]);return [A,B]};
const point=(a,b,p)=>[a[0]*p[0]-a[1]*p[1],b[0]*p[0]-b[1]*p[1],a[0]*p[1]+a[1]*p[0]+p[2],b[0]*p[1]+b[1]*p[0]];
const pBig=(a,b,p)=>point(a,b,p.map(BigInt));
function dist(P,Q,D){let [a,b,c,d]=P.map((x,i)=>x-Q[i]);return [a*a+c*c+D*(b*b+d*d),(a*b+c*d)+(a*b+c*d)]}
let scopes=[],pairs=0, configs=0;
for(let s of scan.scopes){let [A,B]=make(s.w,s.h,s.r,s.split),min=Infinity,nonparallel=Infinity,improved=0;
for(let D of [2,3,5])for(let ax=-2;ax<=2;ax++)for(let ay=-2;ay<=2;ay++)for(let bx=-2;bx<=2;bx++)for(let by=-2;by<=2;by++){if(!bx&&!by)continue;let a=[ax,ay],b=[bx,by],P=A.map(p=>point(a,b,p)),Q=B.map(p=>point(a,b,p)),S=new Set();if(new Set(P.concat(Q).map(p=>p.join(","))).size!==2*s.n)throw Error("not disjoint");
for(let u of P)for(let v of Q){S.add(dist(u,v,D).join(","));pairs++}
configs++;min=Math.min(min,S.size);if(ax*by!==ay*bx)nonparallel=Math.min(nonparallel,S.size);if(S.size<s.generic)improved++;
}if(min!==s.min||nonparallel!==s.nonparallel||improved!==s.improved)throw Error("scan discrepancy");scopes.push({n:s.n,split:s.split,min,nonparallel,improved})}
let crtScopes=[],crtPairs=0,allocated=0,blockChecks=0,assignedPairs=0;
const abs=x=>x<0n?-x:x, gcd=(x,y)=>{x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x};
for(let s of crt){let [A,B]=make(s.w,s.h,s.r,"checker"),a=s.a.map(BigInt),b=s.b.map(BigInt),D=BigInt(s.D),P=A.map(p=>pBig(a,b,p)),Q=B.map(p=>pBig(a,b,p));if(new Set(P.concat(Q).map(p=>p.join(","))).size!==2*s.n)throw Error("overlap");
let H=BigInt(s.heightBound),period=1n,used=new Set(),S=new Map(),c=0n,maxPin=0,primesForLabel=s.alloc.map(block=>{let M=new Map();for(let {p,root,d,t} of block){let q=BigInt(p),z=BigInt(root),n=Number(p);if(n%4!==1||used.has(p))throw Error("bad prime");for(let i=2;i*i<=n;i++)if(n%i===0)throw Error("composite");if((z*z+1n)%q!==0n)throw Error("bad root");used.add(p);period*=q;allocated++;let [dx,dy]=d.map(BigInt),T=BigInt(t),u=a[0]*dx-a[1]*dy+z*(a[0]*dy+a[1]*dx+T),v=b[0]*dx-b[1]*dy+z*(b[0]*dy+b[1]*dx);if(u%q!==0n||v%q!==0n)throw Error("assignment");let key=[dx,dy,T].join(",");if(!M.has(key))M.set(key,[]);M.get(key).push(q)}return M});if(period!==BigInt(s.period)||period!==b[0]*b[0]+b[1]*b[1]||H*10n**BigInt(s.exponent)>=period)throw Error("size");
for(let i=0;i<P.length;i++){let pin=new Map();for(let j=0;j<Q.length;j++){let [R,I]=dist(P[i],Q[j],D),key=[R,I].join(","),label=A[i].map((x,k)=>x-B[j][k]).join(",");S.set(key,(S.get(key)||0)+1);pin.set(key,(pin.get(key)||0)+1);c=gcd(gcd(c,R),I);crtPairs++;for(let M of primesForLabel){let pp=M.get(label);if(!pp?.length)throw Error("missing label");for(let p of pp){if(R%p!==0n||I%p!==0n)throw Error("not covered");assignedPairs++}blockChecks++}}maxPin=Math.max(maxPin,...pin.values())}
let hist={};for(let v of S.values())hist[v]=(hist[v]||0)+1;if(S.size!==s.K||c!==1n||JSON.stringify(hist)!==JSON.stringify(s.histogram)||maxPin!==s.pinnedMax)throw Error("CRT discrepancy");crtScopes.push({n:s.n,K:S.size,pinnedMax:maxPin,histogram:hist,exponent:s.exponent})}
return {configs,pairs,scopes,crtScopes,crtPairs,allocated,blockChecks,assignedPairs}
}
const fs=require("fs");console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync("quadratic-scan.json")),JSON.parse(fs.readFileSync("quadratic-crt.json"))),null,2));
