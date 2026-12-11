function replay(data){
const mod=(x,p)=>(x%p+p)%p, check=(v,msg)=>{if(!v)throw Error(msg)};
const square=x=>x*x;
function power(a,n,p){let r=1n;while(n){if(n&1n)r=r*a%p;a=a*a%p;n>>=1n}return r}
function factor(p){for(let b=1n;b*b<p;b++){let d=p-b*b;let a=BigInt(Math.floor(Math.sqrt(Number(d))));if(a>=b&&a*a===d)return [a,b]}throw Error("factor")}
function gcd(a,b){while(b){let r=a%b;a=b;b=r}return a}
return data.map(row=>{
const R=row.seed.reduce((x,p)=>x*BigInt(p[0]),1n),S=row.seed.reduce((x,p)=>x*BigInt(p[1]),1n),T=BigInt(row.T),Q=BigInt(row.Q),M=Q/5n,L=BigInt(row.L);
const ps=row.seed.flat().map(BigInt).concat(T),f=ps.map(factor),groupCount=2**ps.length,A=[],B=[],targeted=new Map();
for(let mask=0;mask<groupCount;mask++){
let a=1n,b=0n,r=0n;
for(let i=0;i<ps.length;i++){
let [x,y]=f[i],p=ps[i];if((mask>>i)&1)y=-y;
[a,b]=[a*x-b*y,a*y+b*x];let residue=mod(x*power(mod(y,p),p-2n,p),p),w=Q/p;
r+=w*power(w%p,p-2n,p)*residue;
}
const w=Q/5n,inv=power(w%5n,3n,5n),rg=mod(r+3n*w*inv,Q),rh=mod(r+2n*w*inv,Q);
let c=(mask>>(ps.length-1))&1?S:R;
const k0=mod((rh-rg)*power(mod(4n*M*c,5n),3n,5n),5n);check(k0>0n,"shift");
let xg=rg+Q*(rg%2n===0n?2n:1n),xh=xg+4n*M*c*(k0+5n*(L-1n));
const U=[2n*a-b,a+2n*b],V=[2n*a+b,2n*b-a];
for(let j=0n;j<L;j++)A.push({u:U,x:xh+4n*c*Q*j,group:mask,first:true,index:j});
for(let j=0n;j<L;j++)A.push({u:V,x:xg+4n*c*Q*j,group:mask,first:false,index:j});
for(let k=0n;k<2n*L;k++){let t=c*(k0+5n*k);B.push({z:[-2n*b*t,2n*a*t],group:mask,index:k});}
}
function d(A,B,ctrl){let [a,b]=A.u,[u,v]=B.z,x=A.x+(ctrl&&A.first?2n*Q:0n);return square(x-a*u-b*v)+square(1n-a*v+b*u)}
let total=0,exactVectorChecks=0,quotientChecks=0;
for(let z of B){let c=(z.group>>(ps.length-1))&1?S:R;for(let p of [5n,...ps]){check((z.z[0]%p===0n&&z.z[1]%p===0n)===(c%p===0n),"rational support");quotientChecks++}}
const m=A.length;
for(let g=0;g<groupCount;g++)for(let j=0n;j<L;j++)for(let k=0n;k<L;k++){
let x=A[g*2*Number(L)+Number(j)],y=A[g*2*Number(L)+Number(L+k)],z=B[g*2*Number(L)+Number(L-1n+j-k)];
let vec=(p)=>{let [a,b]=p.u,[u,v]=z.z;return [p.x-a*u-b*v,1n-a*v+b*u]};
const [ar,ai]=vec(x),[br,bi]=vec(y);check(ar===br&&ai===bi,"normalized vector equality");let val=ar*ar+ai*ai;check(!targeted.has(val),"distinct witnesses");targeted.set(val,true);exactVectorChecks++;
}
let results=[];
for(let ctrl of [false,true]){
const counts=new Map();let divisor=0n;
for(const a of A)for(const b of B){const val=d(a,b,ctrl);check(val>0n,"positive");divisor=gcd(divisor,val);counts.set(val,(counts.get(val)||0)+1);total++}
const histogram={};for(const [label,c] of counts){histogram[c]=(histogram[c]||0)+1;if(!ctrl&&c>1)check(c===2&&targeted.has(label),"all collisions designated")}
check(divisor===1n,"primitive");check(counts.size===(ctrl?row.control.K:row.constructed.K),"complete count");
results.push({K:counts.size,histogram});
}
return {n:m,edges:total,exactVectorChecks,quotientChecks,constructed:results[0],control:results[1]}
})}
const fs=require('fs');const path=require('path');console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(path.join(__dirname,'chord-coupling.json'),'utf8'))),null,2));
