function experiment(){
const assert=(x,m)=>{if(!x)throw Error(m)}, add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],cj=a=>[a[0],-a[1]],N=a=>a[0]*a[0]+a[1]*a[1],mod=(a,p)=>((a%p)+p)%p, gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a}, inv=(a,p)=>{let [r,s,t,u]=[p,mod(a,p),0n,1n];while(s){let k=r/s;[r,s]=[s,r-k*s];[t,u]=[u,t-k*u]}assert(r===1n,"inverse");return mod(t,p)}, div=(a,b)=>{let c=mul(a,cj(b)),n=N(b);assert(c.every(x=>x%n===0n),"divide");return c.map(x=>x/n)},rnd=(x,d)=>x>=0n?(2n*x+d)/(2n*d):-rnd(-x,d),reduce=(w,L)=>sub(w,mul(L,mul(w,cj(L)).map(x=>rnd(x,N(L))))),prime=p=>{for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>1};
let small=[5,13,17,29,37],big=[];for(let p=100001;big.length<5;p+=4)if(prime(p))big.push(p);
let ps=[...small,...big].map(BigInt),pis=ps.map(p=>{for(let a=1n;a*a<p;a++){let b=BigInt(Math.floor(Math.sqrt(Number(p-a*a))));if(a*a+b*b===p)return[a,b]}throw Error("split")}),q=ps.reduce((a,b)=>a*b,1n),P=ps.slice(0,5).reduce((a,b)=>a*b,1n);
let combos=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++)combos.push((1<<i)|(1<<j)|(1<<k));let ca=Array.from({length:5},(_,i)=>(1<<i)|(1<<((i+1)%5))|(1<<((i+2)%5))),cb=combos.filter(x=>!ca.includes(x));
const residue=(z,pi,p)=>mod(z[0]-z[1]*pi[0]*inv(pi[1],p),p), full=(s,j)=>!!(s&(1<<j));
function make(color,count,mode){
let out=[];
for(let u of color?cb:ca)for(let v of combos){
let s=u|(v<<5),g=[1n,0n],Z=1n, factors=[];
for(let j=0;j<10;j++){
let pi=color?cj(pis[j]):pis[j];if(full(s,j)){g=mul(g,[ps[j],0n]);Z*=ps[j]}else g=mul(g,pi);
if(j<5)factors.push(full(s,j)?cj(pi):pi);
}
let w=[0n,0n],L=[1n,0n];
if(mode!=="control")for(let j=0;j<5;j++){
let pi=factors[j],p=ps[j],target=mode==="affine"?1n:0n,r=mod(target*inv(residue(div(g,pi),pi,p),p),p),t=mod((r-residue(w,pi,p))*inv(residue(L,pi,p),p),p);w=add(w,mul(L,[t,0n]));L=mul(L,pi);w=reduce(w,L);
}
let candidates=[];
for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++){let z=mul(g,add(w,mul(L,[BigInt(x),BigInt(y)])));if(mod(z[0]+z[1],2n)!==BigInt(color)||N(z)===0n)continue;
if(ps.some((p,j)=>!full(s,j)&&residue(z,cj(color?cj(pis[j]):pis[j]),p)===0n))continue;
candidates.push(z)}
candidates.sort((a,b)=>N(a)<N(b)?-1:N(a)>N(b)?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:1);
assert(candidates.length>=count,"candidate shortage");
for(let z of candidates.slice(0,count))out.push({z,s,Z});
}
return out}
let cases=[];
for(let count of [1,2,4])for(let mode of ["control","powered","affine"]){
let A=make(0,count,mode),B=make(1,count,mode),n=A.length;assert(B.length===n,"balance");let K=new Set(),rows=A.map(()=>new Set()),cols=B.map(()=>new Set()),g=0n,both=0,da=0,db=0,exceptions=0,shared=0,maxNorm=0n;for(let a of [...A,...B])if(N(a.z)>maxNorm)maxNorm=N(a.z);
assert(new Set([...A,...B].map(a=>a.z.join(","))).size===2*n,"distinct");
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=A[i],b=B[j],k=N(sub(a.z,b.z)),d=gcd(a.Z,b.Z),e=q/gcd(q,k),h=k*e/q;assert(k>0n&&k*e%q===0n&&h%d===0n,"label");let x=gcd(h,a.Z)!==d,y=gcd(h,b.Z)!==d;if(x)da++;if(y)db++;if(x&&y)both++;assert((a.s&b.s&31)!==0&&(a.s&b.s&992)!==0,"shared");shared++;if(mode!=="control"){assert(x&&y,"both forced");for(let t=0;t<5;t++)if(full(a.s,t)!==full(b.s,t)){assert(k%(ps[t]*ps[t])===0n,"extra");exceptions++}}
K.add(k.toString());rows[i].add(k.toString());cols[j].add(k.toString());g=gcd(g,k)}
assert(g===1n,"primitive");assert(maxNorm<q*q/10000n,"physical radius");
cases.push({mode,n,K:K.size,minA:Math.min(...rows.map(s=>s.size)),minB:Math.min(...cols.map(s=>s.size)),both,da,db,exceptions,shared,gcd:String(g),maxNorm:String(maxNorm),radiusRatio:Math.sqrt(Number(maxNorm)/Number(q*q)),A:A.map(a=>({z:a.z.map(String),s:a.s})),B:B.map(a=>({z:a.z.map(String),s:a.s}))});
}
return {small,big,q:String(q),P:String(P),cases}
}
console.log(JSON.stringify(experiment(),null,2));
