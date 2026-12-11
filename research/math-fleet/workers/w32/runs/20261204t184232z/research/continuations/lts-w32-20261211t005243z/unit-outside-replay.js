function replay(data){
const mod=(a,p)=>(a%p+p)%p,check=(v,m)=>{if(!v)throw Error(m)},abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t}return a}
function exp(a,n,p){let r=1n;a=mod(a,p);while(n){if(n&1n)r=r*a%p;a=a*a%p;n>>=1n}return r}
function factor(p){for(let b=1n;b*b<p;b++){let a=BigInt(Math.floor(Math.sqrt(Number(p-b*b))));if(a>=b&&a*a+b*b===p)return [a,b]}throw Error("factor")}
return data.filter(x=>x.configuration).map(row=>{
const c=row.configuration,L=BigInt(c.L),q=c.seed.flat().map(BigInt).concat(BigInt(c.T)),Q=BigInt(c.Q),R=c.seed.reduce((a,p)=>a*BigInt(p[0]),1n),S=c.seed.reduce((a,p)=>a*BigInt(p[1]),1n);
let axes=[],B=[],used=new Set(),shift=new Set(),inverseChecks=0;
const factors=q.map(factor);
for(let h=0;h<2**q.length;h++){
let a=1n,b=0n,r=0n,roots=[];
for(let i=0;i<q.length;i++){let [u,v]=factors[i],p=q[i];if(h>>i&1)v=-v;[a,b]=[a*u-b*v,a*v+b*u];let t=mod(-u*exp(v,p-2n,p),p);roots.push(t);let w=Q/p;r-=t*w*exp(w,p-2n,p)}
r=mod(r,Q);axes.push({a,b,r,x:r+Q*(r%2n===0n?2n:1n),roots});
}
for(const selected of c.selected){let sc=selected.scale,cc=sc?S:R,E=Q/cc,k=BigInt(selected.k),h=selected.h,g=selected.g;
check(!used.has(h)&&!used.has(g),"pair matching");used.add(h);used.add(g);shift.add(h);
let ca=1n,cb=0n,da=1n,db=0n;
for(let i=0;i<q.length;i++){let [a,b]=factors[i];if(h>>i&1)b=-b;const same=axes[h].roots[i]===axes[g].roots[i];check(same===(cc%q[i]===0n),"flip exactly U");if(same)[ca,cb]=[ca*a-cb*b,ca*b+cb*a];else [da,db]=[da*a-db*b,da*b+db*a]}
check(ca*ca+cb*cb===cc&&da*da+db*db===E,"norm factors");
check(mod(1n+da*k*cc*cc,E)===0n&&2n*abs(k)<E,"unique centered inverse");
let z=[-cb*cc*k,ca*cc*k],delta=2n*db*cc*cc*k;
check(z.map(String).join(",")===selected.z.join(","),"pin reconstruct");
if(delta>=0n)axes[h].x=axes[g].x+delta;else axes[g].x=axes[h].x-delta;
check(String(axes[h].x)===selected.x&&String(axes[g].x)===selected.y,"scalar reconstruct");
B.push({z,sc,h,g});inverseChecks++;
}
for(let sc=0;sc<2;sc++){let cc=sc?S:R;for(let j=1n;B.filter(b=>b.sc===sc).length<c.n/2;j++){if(gcd(j,Q/cc)!==1n)continue;B.push({z:[2n*cc*j,0n],sc})}}
let supportChecks=0,vectorPairs=0,nonassociateCollisionCount=0,edgeChecks=0,pinPairs=0;
for(const b of B){let cc=b.sc?S:R;for(let i=0;i<q.length;i++){let p=q[i],t=axes[0].roots[i],v=mod(b.z[0]+t*b.z[1],p),w=mod(b.z[0]-t*b.z[1],p);check((cc%p===0n)?v===0n&&w===0n:v!==0n&&w!==0n,"outside unit");supportChecks++}}
let results=[];
for(let ctrl of [false,true]){
let all=new Map(),gcdD=0n;
for(const b of B){let vecs=new Map(),pinNorms=new Map(),axisPairs=new Set();let [u,v]=b.z;
for(let h=0;h<axes.length;h++){const a=axes[h];let y=1n-a.a*v+a.b*u;
for(let j=0n;j<L;j++){let x=a.x+2n*Q*j+(ctrl&&shift.has(h)?2n*Q*L:0n)-a.a*u-a.b*v,D=x*x+y*y;
check(D>0n,"positive");all.set(D,(all.get(D)||0)+1);gcdD=gcd(gcdD,D);edgeChecks++;
if(!ctrl){let key=x+","+y;if(vecs.has(key)){let old=vecs.get(key);check(old!==h,"different axis");axisPairs.add([Math.min(old,h),Math.max(old,h)].join(","));vectorPairs++}else vecs.set(key,h);
if(pinNorms.has(D)&&pinNorms.get(D)!==key)nonassociateCollisionCount++;else pinNorms.set(D,key)}
}}
if(!ctrl){check(axisPairs.size<=1,"unique exact-vector pair");if(axisPairs.size)pinPairs++}
}
let histogram={};for(let n of all.values())histogram[n]=(histogram[n]||0)+1;check(all.size===(ctrl?c.control.K:c.constructed.K)&&gcdD===1n,"palette count");
results.push({K:all.size,histogram});
}
check(vectorPairs===c.witnesses&&pinPairs===c.selected.length,"exact transport totals");
return {n:c.n,inverseChecks,supportChecks,vectorPairs,pinPairs,distinctVectorSameNormPinnedMatches:nonassociateCollisionCount,edgeChecks,constructed:results[0],control:results[1]}
})}
const fs=require('fs');const path=require('path');console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(path.join(__dirname,'unit-outside-divisor.json'),'utf8'))),null,2));
