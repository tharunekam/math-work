function experiment(){
const mod=(x,p)=>(x%p+p)%p, sq=(x,y)=>x*x+y*y, mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], abs=x=>x<0n?-x:x;
const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
function inv(a,p){let t=0n,u=1n,r=p,s=mod(a,p);while(s){let q=r/s;[r,s]=[s,r-q*s];[t,u]=[u,t-q*u]}if(r!==1n)throw Error("inverse");return mod(t,p)}
function prime(p){for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>1}
function primes(start,n){let out=[];for(let p=start;p<start+100000&&out.length<n;p++)if(p%12===1&&prime(p))out.push(BigInt(p));return out}
function data(p){let a=1n,b=0n;for(;a*a<p;a++){let c=p-a*a;let y=BigInt(Math.floor(Math.sqrt(Number(c))));if(y*y===c){b=y;break}}if(!b)throw Error("split");let root=mod(-a*inv(b,p),p),w=2n;while(mod(w*w+w+1n,p)!==0n)w++;return {p,a,b,root,w}}
function round(a,b){return a<0n?-round(-a,b):(2n*a+b)/(2n*b)}
function center(z,G,P){let [a,b]=G;let u=round(z*a,P),v=round(-z*b,P);let [x,y]=mul(G,[u,v]);return [z-x,-y]}
function tags(){let a=[];for(let x=0;x<243;x++){let v=x,t=[];for(let j=0;j<5;j++){t.push(v%3);v=Math.floor(v/3)}if(t.filter(Boolean).length<=2)a.push(t)}return a.flatMap(x=>a.map(y=>x.concat(y)))}
let results=[];
for(let list of [[...primes(13,10)],[...primes(13,5),...primes(1000,5)],[...primes(13,5),...primes(100000,5)]]){
let d=list.map(data),P=list.reduce((a,b)=>a*b,1n),G=d.reduce((g,x)=>mul(g,[x.a,x.b]),[1n,0n]);
let C=d.map(({p})=>P/p*inv(P/p,p)), all=tags().map(tag=>{let vals=tag.map((e,i)=>e===0?1n:e===1?d[i].w:mod(d[i].w*d[i].w,d[i].p));
let z=mod(vals.reduce((a,v,i)=>a+v*C[i],0n),P);
// Independent incremental rational CRT.
let zz=0n, pp=1n;for(let i=0;i<d.length;i++){let p=d[i].p;zz+=pp*mod((vals[i]-zz)*inv(pp,p),p);pp*=p}if(zz!==z)throw Error("CRT mismatch");
let [x,y]=center(z,G,P);for(let i=0;i<d.length;i++)if(mod(x+d[i].root*y,d[i].p)!==vals[i])throw Error("membership");
return {tag,x,y,h:sq(x,y)}}).sort((a,b)=>a.h<b.h?-1:a.h>b.h?1:a.tag.join("").localeCompare(b.tag.join("")));
if(new Set(all.map(a=>`${a.x},${a.y}`)).size!==all.length)throw Error("duplicate");
for(let n of [16,32,64,128,256])for(let mode of ["alternate","halves"]){
let near=all.slice(0,2*n),A=mode==="alternate"?near.filter((_,i)=>i%2===0):near.slice(0,n),B=mode==="alternate"?near.filter((_,i)=>i%2===1):near.slice(n);
let hist=new Map(),check=new Map(),groups=new Map(),vec=new Map(),g=0n,X=0n,minSupport=10;
for(let a of A)for(let b of B){let x=a.x-b.x,y=a.y-b.y,t=sq(x,y),tt=a.h+b.h-2n*(a.x*b.x+a.y*b.y);if(t!==tt||t===0n)throw Error("norm");
let mask=0,z=0;for(let i=0;i<10;i++){let p=d[i].p,r=mod(x+d[i].root*y,p);if(a.tag[i]===b.tag[i]){if(r!==0n||t%p!==0n)throw Error("zero");mask|=1<<i;z++}else{if(r===0n||mod(r**6n+27n,p)!==0n)throw Error("sixth")}}if(!(mask&31)||!(mask&992))throw Error("block");
minSupport=Math.min(minSupport,z);g=gcd(g,t);if(t>X)X=t;
hist.set(t,(hist.get(t)||0)+1);check.set(tt,(check.get(tt)||0)+1);
let vk=`${x},${y}`,v=vec.get(vk)||{count:0,z};v.count++;vec.set(vk,v);
let canonical=x<0n||(x===0n&&y<0n)?[-x,-y]:[x,y],key=canonical.join(",");
if(!groups.has(t))groups.set(t,new Map());groups.get(t).set(key,{v:canonical,mask});
}
if(hist.size!==check.size||[...hist].some(([t,c])=>check.get(t)!==c))throw Error("hist");
let maxRep=0;for(let v of vec.values()){if(v.count>3**v.z)throw Error("vector cap");maxRep=Math.max(maxRep,v.count)}
let collisions=0,forced=0;
for(let [t,grp] of groups){let vv=[...grp.values()];if(P>2n*t**3n*list.filter(p=>t%p===0n).reduce((a,b)=>a*b,1n)){forced++;if(vv.length!==1)throw Error("global rigidity")}
for(let i=0;i<vv.length;i++)for(let j=0;j<i;j++){let a=vv[i],b=vv[j],D=1n;for(let k=0;k<10;k++)if(((a.mask^b.mask)>>k)&1)D*=list[k];let pow6=v=>{let v2=mul(v,v);return mul(mul(v2,v2),v2)},u=pow6(a.v),w=pow6(b.v),gap=sq(u[0]-w[0],u[1]-w[1]),L=P/D;if(gap===0n||gap%(L*L)!==0n||L>2n*t**3n)throw Error("collision");collisions++}}
results.push({primes:list.map(String),n,mode,actual:hist.size,gcd:String(g),X:String(X),P:String(P),minSupport,maxRep,distinctVectors:vec.size,antipodalCollisionPairs:collisions,forcedFibers:forced,gridReference: (()=>{let m=Math.ceil(Math.sqrt(2*n)),S=new Set();for(let x=0;x<m;x++)for(let y=0;y<m;y++)if((x+y)%2===1)S.add(x*x+y*y);return S.size})(),A:A.map(a=>[String(a.x),String(a.y)]),B:B.map(a=>[String(a.x),String(a.y)])});
}}
return results;
}
console.log(JSON.stringify(experiment(),null,2));
