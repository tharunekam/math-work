// Exact BigInt replay; node direction_pair_lifts.js > results.json
function main(){
const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}, mod=(a,m)=>((a%m)+m)%m;
const pow=(a,b,p)=>{let x=1n;a=mod(a,p);while(b){if(b&1n)x=x*a%p;a=a*a%p;b>>=1n}return x},inv=(a,p)=>{if(mod(a,p)===0n)throw Error("zero inverse");return pow(a,p-2n,p)};
const chk=(x,m)=>{if(!x)throw Error(m||"assertion")};
const primes=(lo,hi,n)=>{let a=[];for(let p=lo+(1-lo%4+4)%4;hi===null||p<hi;p+=4){let ok=p>2;for(let d=3;ok&&d*d<=p;d+=2)if(p%d===0)ok=false;if(ok){a.push(p);if(n!==null&&a.length===n)break}}return a};
const root=p=>{for(let a=2n;a<p;a++){let t=pow(a,(p-1n)/4n,p);if(t*t%p===p-1n)return t}throw Error("root")};
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],sc=(a,k)=>[k*a[0],k*a[1]],norm=a=>a[0]*a[0]+a[1]*a[1],dot=(a,b)=>a[0]*b[0]+a[1]*b[1],det=(a,b)=>a[0]*b[1]-a[1]*b[0];
const gm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=a=>[a[0],-a[1]],vn=a=>norm(a[0])+norm(a[1]),inn=(a,b)=>add(gm(conj(a[0]),b[0]),gm(conj(a[1]),b[1]));
const rnd=(a,b)=>(a<0n?-1n:1n)*((2n*abs(a)+b)/(2n*b));
const gauss=(P,lam,mirror)=>{let u=mirror?[1n,lam]:[[1n,0n],lam],v=mirror?[0n,P]:[[0n,0n],[P,0n]],n=mirror?norm:vn,steps=0;for(;;){if(n(u)>n(v))[u,v]=[v,u];let d=n(u);if(mirror)v=sub(v,sc(u,rnd(dot(u,v),d)));else{let q=inn(u,v).map(x=>rnd(x,d));v=v.map((x,i)=>sub(x,gm(q,u[i])))}steps++;if(n(v)>=d)break}
if(mirror){chk(abs(det(u,v))===P);chk(3n*n(u)*n(v)<=4n*P*P)}else{chk(norm(sub(gm(u[0],v[1]),gm(u[1],v[0])))===P*P);chk(2n*norm(inn(u,v))<=n(u)**2n);chk(n(u)*n(v)<=2n*P*P)}return [u,v,steps]};
const dir=d=>{let g=gcd(d[0],d[1]),a=d[0]/g,b=d[1]/g;if(b<0n||b===0n&&a<0n){a=-a;b=-b}return [a,b]},key=d=>d.join(","),read=s=>s.split(",").map(BigInt),lex=(a,b)=>a[0]===b[0]?(a[1]<b[1]?-1:a[1]>b[1]?1:0):a[0]<b[0]?-1:1;
const pairkey=(a,b)=>[a,b].sort(lex).map(key).join("|");
const inc=(m,k,c=1)=>m.set(k,(m.get(k)||0)+c);
const solve=(s,shape,mode)=>{
const mirror=shape==="mirror",A=[],B=[];for(let x=0;x<s;x++)for(let y=0;y<s;y++){
if(mirror){((x+y)%2?B:A).push([BigInt(x),BigInt(y)])}else if(shape==="slab"||x+y<s){A.push([BigInt(x),BigInt(y)]);B.push([BigInt(x),BigInt(y+s)])}}
let n=A.length;chk(n===B.length);const dc=new Map;for(const a of A)for(const b of B)inc(dc,key(sub(b,a)));
let D=[...dc.keys()].map(read),dirs=[...new Set(D.map(d=>key(dir(d))))].map(read),T=dirs.length,m=Math.ceil(T/2),d2=0n,cmax=0n,dm=0n;
for(const d of D)for(const x of d)if(abs(x)>cmax)cmax=abs(x);
for(const d of dirs){if(norm(d)>d2)d2=norm(d);for(const e of dirs)if(abs(det(d,e))>dm)dm=abs(det(d,e))}
let pairs0=[],pairs1=[];
if(mirror){let mm=new Map;for(const d of dirs){const e=dir([d[1],d[0]]);chk(key(e)!==key(d));mm.set(pairkey(d,e),[d,e].sort(lex))}
pairs0=[...mm.values()].sort((a,b)=>lex(a[0],b[0])||lex(a[1],b[1]));chk(pairs0.length*2===T);pairs1=pairs0;
}else{dirs.sort((a,b)=>Number(det(a,b))); // sorting by slope, sign only
for(let i=0;i<T-1;i+=2)pairs0.push([dirs[i],dirs[i+1]]);
for(let i=1;i<T-1;i+=2)pairs1.push([dirs[i],dirs[i+1]]);
if(T%2){pairs0.push([dirs[T-1],dirs[0]]);pairs1.push([dirs[0],dirs[2]])}else pairs1.push([dirs[T-1],dirs[0]]);
chk(pairs0.length===m&&pairs1.length===m);let ed=new Set(pairs0.map(x=>pairkey(...x)));chk(pairs1.every(x=>!ed.has(pairkey(...x))))}
let R=Math.max(1009,10*Number(d2),80*T,2*Number(cmax),2*Number(dm)),bl=[mode==="dense"?primes(R,2*R,null):primes(R,null,m),primes(4*R,null,m),primes(Math.max(1000000,8*R),null,m)];
chk(bl.every(x=>x.length>=m));chk(bl[0].at(-1)<bl[1][0]&&bl[1].at(-1)<bl[2][0]);
let P=1n,lam=mirror?0n:[0n,0n],recs=[];
for(let j=0;j<bl.length;j++)for(let i=0;i<bl[j].length;i++){
let p=BigInt(bl[j][i]),t=root(p),[r,s0]=(j%2===0||mode==="repeat"?pairs0:pairs1)[i%m];chk(p>dm&&p>cmax);
let z;
if(mirror){chk(p>d2);z=mod(-(r[0]+t*r[1])*inv(r[1]+t*r[0],p),p);lam+=P*mod((z-lam)*inv(P,p),p)}
else{let lp=mod(-r[0]*inv(r[1],p),p),lm=mod(-s0[0]*inv(s0[1],p),p);z=[mod((lp+lm)*inv(2n,p),p),mod((lp-lm)*inv(2n*t,p),p)];lam=lam.map((x,j)=>x+P*mod((z[j]-x)*inv(P,p),p))}
P*=p;recs.push([p,t,r,s0])}
chk(8n*recs.reduce((a,r)=>a+P/r[0],0n)<P);
let [u,v,steps]=gauss(P,lam,mirror),pmax=recs.at(-1)[0];chk((mirror?2n*norm(u):vn(u))*d2>=pmax);
let k=0,z,w,co;
for(;k<=4*recs.length+1;k++){
let kk=BigInt(k);
if(mirror){co=add(u,sc(v,kk));if((co[0]+co[1])%2n!==0n&&gcd(...co)===1n){z=co;w=[co[1],co[0]];break}}
else{[z,w]=u.map((x,j)=>add(x,sc(v[j],kk)));if(recs.every(([p,t])=>mod(z[0]+t*z[1],p)!==0n&&mod(z[0]-t*z[1],p)!==0n))break}}
chk(k<=4*recs.length+1);chk(det(z,w)!==0n);
const f=d=>add(sc(z,d[0]),sc(w,d[1]));
for(const [p,t,r,s0] of recs){chk(mod(det(z,w),p)!==0n);let a=f(r),b=f(s0);chk(mod(a[0]+t*a[1],p)===0n&&mod(b[0]-t*b[1],p)===0n)}
let AA=A.map(f),BB=B.map(f);chk(new Set([...AA,...BB].map(key)).size===2*n);
let hist=new Map,hh=new Map,fi=new Map,gg=0n,height=0n;
for(const a of AA)for(const b of BB){let N=norm(sub(b,a));chk(N>0n);inc(hist,N.toString());gg=gcd(gg,N)}
chk(gg===1n);
for(const [d,c] of dc){let [x,y]=read(d),N=norm(z)*x*x+2n*dot(z,w)*x*y+norm(w)*y*y,K=N.toString();inc(hh,K,c);if(!fi.has(K))fi.set(K,new Set);fi.get(K).add(key(dir([x,y])))}
chk(hist.size===hh.size&&[...hist].every(([k,v])=>hh.get(k)===v));let maxFiber=Math.max(...[...fi.values()].map(x=>x.size));chk(maxFiber<=2);
for(const b of bl)for(const N of hist.keys())chk(b.some(p=>BigInt(N)%BigInt(p)===0n),"cover");
if(mirror)chk(hist.size===s*(s-1)/2&&maxFiber===2);else if(mode!=="repeat")chk(hist.size===D.length);
for(const d of [...AA,...BB])for(const x of d)if(abs(x)>height)height=abs(x);
let power=Math.max(0,P.toString().length-height.toString().length-1);chk(height*10n**BigInt(power)<P);
return {s,shape,mode,n,directions:T,minimum_block_budget:m,blocks:bl.map(x=>x.length),P_digits:P.toString().length,height_digits:height.toString().length,sparsity_power:power,actual_K:hist.size,difference_vectors:D.length,cross_pairs:n*n,coverage_pair_blocks:3*n*n,primitive:true,max_direction_fiber:maxFiber,k,reduction_steps:steps,weighted_mass:recs.reduce((a,r)=>a+Math.log(Number(r[0]))/Number(r[0]),0),z:z.map(String),w:w.map(String),period:String(P),blocks_primes:bl};
};
let results=[];for(let s of [3,5,8])for(let shape of ["slab","triangle"])for(let mode of ["alternate","repeat"])results.push(solve(s,shape,mode));for(let s of [3,5])for(let shape of ["slab","triangle"])results.push(solve(s,shape,"dense"));for(let s of [4,6,8,12])for(let mode of ["minimal","dense"])if(!(s===12&&mode==="dense"))results.push(solve(s,"mirror",mode));
return results;
}
console.log(JSON.stringify(main(),null,2));
