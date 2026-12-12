function central(){
const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],bar=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,mod=(a,m)=>(a%m+m)%m;
function inv(a,m){let x=1n,y=0n,b=m;a=mod(a,m);while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inv");return mod(x,m)}
function crt(rs,ms){let x=0n,M=1n;for(let i=0;i<ms.length;i++){x+=M*mod((rs[i]-x)*inv(M,ms[i]),ms[i]);M*=ms[i]}return mod(x,M)}
function gp(p){for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b)&&a<b)return [BigInt(b),BigInt(a)]}throw Error("rep")}
function pow(z,k){let w=[1n,0n];for(let j=0;j<k;j++)w=mul(w,z);return w}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
function val(a,p){if(a===0n)return Infinity;let e=0;while(a%p===0n){a/=p;e++}return e}
function root(p,k){let q=BigInt(p)**BigInt(k),[a,b]=pow(gp(p),k);return mod(-a*inv(b,q),q)}
function pal(A,B,M,ps,ks,check){let n=A.length,set=new Set,gg=0n,minA=n,minB=n,maxFiber=1,coll=0,certs=0;let seen=new Set([...A,...B].map(a=>String(a.z)));if(n!==B.length||seen.size!==2*n)throw Error("distinct");let maxR=[...A,...B].map(a=>N(a.z)).reduce((a,b)=>a>b?a:b,0n);
for(let side=0;side<2;side++)for(let a of side?B:A){let f=new Map;for(let b of side?A:B){let L=N(sub(a.z,b.z));if(L%M)throw Error("div");if(!side){set.add(L/M);gg=gcd(gg,L)}let v=f.get(L)||[];v.push(b);f.set(L,v)}if(side)minB=Math.min(minB,f.size);else minA=Math.min(minA,f.size);
for(let [L,fs] of f){maxFiber=Math.max(maxFiber,fs.length);for(let i=0;i<fs.length;i++)for(let j=0;j<i;j++){coll++;if(check){let b=fs[i],c=fs[j],D=N(sub(b.z,c.z));if(D%2n)throw Error("parity");for(let z=0;z<ps.length;z++){let p=BigInt(ps[z]),k=ks[z],t=a.tag[z],u=b.tag[z],v=c.tag[z],e=val(D,p),l=val(L,p);
if(t!==null){let j0=t[0],bound=k+2*Math.max(j0,k-j0);if(e<bound)throw Error("singleton-target");}
else{let j0=u[0],j1=v[0],bound=j0!==j1?k-Math.abs(j0-j1):u[1]!==v[1]?k:k+2*Math.max(j0,k-j0);if(e<bound)throw Error("singleton-pin");if(j0!==j1&&e!==bound)throw Error("exact");}certs++}}}}}
return {n,K:set.size,minA,minB,maxFiber,coll,certs,sub:maxR<M*M,gcdOverM:String(gg/M),maxR2:String(maxR)}}
function fan(ps,k,js){let ms=ps.map(p=>BigInt(p)**BigInt(k)),M=ms.reduce((a,b)=>a*b,1n),sets=[];
for(let j=0;j<ps.length;j++){let g=gp(ps[j]),local=[];for(let a of js){let z=mul(pow(g,a),pow(bar(g),k-a));for(let u=0;u<4;u++){local.push({z:z.map(x=>x*M/ms[j]),tag:[a,u]});z=mul(z,[0n,1n])}}sets.push(local)}
function mask(side){let points=[{z:[0n,0n],tag:Array(ps.length).fill(null)}];for(let j=side;j<ps.length;j+=2){let newp=[];for(let a of points)for(let b of sets[j]){let tag=a.tag.slice();tag[j]=b.tag;newp.push({z:add(a.z,b.z),tag})}points=newp}return points}
let r=pal(mask(0),mask(1),M,ps,ps.map(()=>k),true);if(r.gcdOverM!==(ps.length%2?"1":"2"))throw Error("gcd");return {ps,k,js,M:String(M),...r}}
let rows=[];for(let ps of [[5,101],[13,17,101,109],[29,37,1009,1013]]){for(let k of ps.length===2?[2,4,8,16]:[2,3,4])rows.push(fan(ps,k,Array.from({length:k+1},(_,i)=>i)));if(ps.length===4)for(let k of [6,10])for(let js of [[0,1,k-1,k],[0,k/2-1,k/2+1,k]])rows.push(fan(ps,k,js))}
function stress(spec){let ms=spec.map(([p,h])=>BigInt(p)**BigInt(h)),M=ms.reduce((a,b)=>a*b,1n),G=[1n,0n],D=1n;
for(let [p,h,t,w] of spec){let g=gp(p);G=mul(G,mul(pow(g,t),pow(bar(g),w)));D*=BigInt(p)**BigInt(Math.max(0,h-Math.min(t,w)))}
let y=crt(spec.map(([p,h])=>D%BigInt(p)===0n?1n:0n),ms),z=[D+y,y],b=mul(G,z),b2=mul(mul(G,[0n,1n]),bar(z)),a1=[],a2=[],cs=[];
for(let j=0;j<spec.length;j++){let [p,h,t,w]=spec[j],g=pow(gp(p),h);a1.push(add(b,g));a2.push(add(b,bar(g)));cs.push(b);if(N(sub(b,b2))%ms[j]**2n)throw Error("same")}
function lift(rs){return [crt(rs.map(a=>a[0]),ms),crt(rs.map(a=>a[1]),ms)]}
let A=[[0n,0n],lift(a1),lift(a2)],B=[b,b2,lift(cs)];
for(let j=1;j<A.length;j++)while([...A.slice(0,j),b,b2].some(a=>String(a)===String(A[j])))A[j]=add(A[j],[M,0n]);
while([...A,b,b2].some(a=>String(a)===String(B[2])))B[2]=add(B[2],[0n,M]);
if(N(b)!==N(b2)||N(sub(b,b2))!==2n*N(G)*D*D)throw Error("sharp");
let certs=[];
for(let [p,h,t,w] of spec){let pr=BigInt(p),e=val(N(sub(b,b2)),pr),bound=t+w+2*Math.max(0,h-Math.min(t,w));if(e!==bound)throw Error("sharp local");let q=pr**BigInt(h),i=root(p,h);let split=([x,y])=>[mod(x+i*y,q),mod(x-i*y,q)],sa=A.map(split),sb=B.map(split);if(new Set(sb.map(String)).size!==1||new Set(sa.map(String)).size<2)throw Error("singleton");for(let a of sa)for(let b of sb)if(mod((a[0]-b[0])*(a[1]-b[1]),q)!==0n)throw Error("cross");for(let j of [0,1])if(!sa.some(a=>mod(a[j]-sb[0][j],pr)!==0n))throw Error("min");certs.push({p,h,t,w,e,bound})}
let r=pal(A.map(z=>({z})),B.map(z=>({z})),M,[],[],false);return {spec,M:String(M),A:A.map(z=>z.map(String)),B:B.map(z=>z.map(String)),expected:String(N(sub(b,b2))),local:certs,...r}}
let sharp=[[[5,4,2,2],[101,5,1,4]],[[13,6,1,5],[109,7,3,4]],[[17,3,1,2],[29,4,4,4],[113,5,0,5]],[[5,5,2,4],[37,6,1,5],[1009,4,2,2]],[[13,8,4,4],[101,9,4,5],[109,5,5,5]]].map(stress);
return {rows,sharp,edges:rows.reduce((s,r)=>s+r.n*r.n,0)+sharp.length*9,collisionCertificates:rows.reduce((s,r)=>s+r.certs,0)}}
console.log(JSON.stringify(central(),null,2));
