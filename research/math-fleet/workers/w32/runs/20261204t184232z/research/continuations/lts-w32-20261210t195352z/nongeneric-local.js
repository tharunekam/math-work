function experiment(){
const ck=(b,m)=>{if(!b)throw Error(m)},abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},mod=(a,m)=>(a%m+m)%m;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b,sc=(a,k)=>a.map(x=>x*k),sub=(a,b)=>a.map((x,i)=>x-b[i]),key=a=>a.join(","),prod=a=>a.reduce(mul,[1n,0n]);
const inv=(a,m)=>{let [r,s,t,u]=[a,m,1n,0n];while(s){let q=r/s;[r,s]=[s,r-q*s];[t,u]=[u,t-q*u]}ck(abs(r)===1n,"inverse");return mod(t*r,m)};
const cases=[[[2,1],[3,2]],[[2,1],[3,2],[10,1]],[[2,1],[3,2],[10,1],[10,3]]];let out=[];
for(let fs0 of cases)for(let s of [3,5,9]){
let fs=fs0.map(a=>a.map(BigInt)),ps=fs.map(norm),Q=ps.reduce((a,b)=>a*b,1n),S=Q*Q,T=34n*S,q=1n+T*T,W=Q*q,M=2n*T*S*q,m=2**fs.length;
let E=ps.map(p=>{let d=1n,z=M;while(z%p===0n){d*=p;z/=p}return z*inv(z,d)}),L0=0n,P=1n;
for(let i=0;i<ps.length;i++){let p=ps[i],a=conj(fs[i]);while(!mul([L0,1n],conj(a)).every(x=>x%p===0n))L0+=P;P*=p}
while(ps.some(p=>(L0*L0+1n)%(p*p)===0n))L0+=Q;
let factors=E.map(e=>[mod(1n-e,M),mod(e,M)]),ee=E.reduce((a,b)=>a+b,0n),base=[mod(2n*(1n-ee),M),mod(-2n*L0*ee,M)],U=[],pairs=[],common=0n;
for(let h=0;h<m;h++){U.push(prod(fs.map((f,i)=>h&(1<<i)?f:conj(f))))}
for(let lift=0n;;lift++){
let z=[base[0]+M*lift,base[1]+M*(lift*lift+1n)];
pairs=[];
for(let h=0;h<m;h++){let [u,v]=mul(z,prod(factors.map((f,i)=>h&(1<<i)?conj(f):f)));ck(v%(2n*T*S)===0n&&u%2n===0n,"scalar integrality");let x=(u+v/T)/2n,y=(u-v/T)/2n;ck(gcd(x,q)===1n&&gcd(y,q)===1n&&gcd(y*y+16n,q)===1n,"buffer units");ck(mul([x,1n],conj(U[h])).every(w=>w%Q===0n)&&mul([y,1n],conj(U[h])).every(w=>w%Q===0n),"orientation");ck(ps.every(p=>(x*x+1n)%(p*p)!==0n&&(y*y+1n)%(p*p)!==0n),"exact p valuation");let K=(x+y)**2n+T*T*(x-y)**2n;if(h===0)common=K;ck(K===common,"common local norm");pairs.push({x,y,u,v});}
if(pairs.every(p=>p.v!==0n))break;
}
const ap=(h,x)=>sc(mul(U[h],[x,q]),q),bp=(h,y,sign)=>mul(U[h],[(q-2n)*y,q*q+sign*2n*T*y]);
let A=[],B=[],X=Array.from({length:m},()=>[]),Y=Array.from({length:m},()=>[]),bKeys=new Set(),ks=[],steps=0, next=0n;
for(let j=0;j<s;j++){
while(true){let k=1n+S*q*next++;steps++;let bb=pairs.flatMap((p,h)=>[bp(h,k*p.y,1n),bp(h,k*p.y,-1n)]);let kk=bb.map(key);if(new Set(kk).size!==kk.length||kk.some(z=>bKeys.has(z)))continue;
ks.push(k);for(let h=0;h<m;h++){X[h].push(k*pairs[h].x);Y[h].push(k*pairs[h].y)}kk.forEach(z=>bKeys.add(z));break}
}
for(let h=0;h<m;h++){
let x0=mod(pairs[h].x,S*q);while(X[h].includes(x0)||X[h].includes(x0+S*q)||X[h].includes(x0+2n*S*q))x0+=3n*S*q;
for(let j=0;j<s;j++){let x=x0+BigInt(j)*S*q;while(X[h].includes(x))x+=BigInt(s)*S*q;X[h].push(x)}
A.push(...X[h].map(x=>ap(h,x)));B.push(...Y[h].flatMap(y=>[bp(h,y,1n),bp(h,y,-1n)]))
}
let n0=A.length, beta=[1n,T],corner=prod([...fs.map(f=>mul(conj(f),conj(f))),mul(conj(beta),conj(beta))]);A.push(corner);B.push(sc(conj(corner),-1n));
ck(new Set(A.concat(B).map(key)).size===A.length+B.length,"disjoint");
let palette=new Set(),G=0n,R=0n,core=new Set(),local=new Set(),hist=new Map(),maxPin=0, minPin=A.length,coreChecks=0,edgeCount=0,commonWitness=0;
for(let i=0;i<A.length;i++){let row=new Map();for(let j=0;j<B.length;j++){let d=norm(sub(A[i],B[j]));edgeCount++;ck(d>0n,"positive");palette.add(d);G=gcd(G,d);row.set(d,(row.get(d)||0)+1);if(i<n0&&j<n0){ck(d%W===0n&&gcd(d/W,W)===1n,"core exact gap");coreChecks++;core.add(d);let h=Math.floor(i/(2*s)),g=Math.floor(j/(2*s));if(h===g){local.add(d);if(j%2===0){let x=X[h][i%(2*s)],y=Y[g][Math.floor((j%(2*s))/2)],gap=x-y;hist.set(gap,(hist.get(gap)||0)+1);ck(d===Q*q*((x+y)**2n+T*T*gap*gap),"local norm");if(i%(2*s)===Math.floor((j%(2*s))/2)&&i%(2*s)<s){ck(d===Q*q*common*ks[i%(2*s)]**2n,"shared label");commonWitness+=2}}}}}
maxPin=Math.max(maxPin,...row.values());minPin=Math.min(minPin,row.size)}
ck(G===1n,"primitive");for(let a of A.concat(B))if(norm(a)>R)R=norm(a);
let replay=new Set(),replayG=0n;for(let a of A)for(let b of B){let d=norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1]);replay.add(d);replayG=gcd(replayG,d)}ck(replayG===G&&replay.size===palette.size&&[...replay].every(x=>palette.has(x)),"replay");
let maxGap=Math.max(...hist.values()),overlap=hist.get(0n)||0;
out.push({primes:ps.map(String),s,m,n:A.length,K:palette.size,coreK:core.size,localK:local.size,commonLabels:s,commonWitness,maxGap,overlap,minPin,maxPin,coreChecks,edgeCount,steps,primitive:String(G),subperiod:R<W**4n,log10RadiusOverPeriod:0.5*Math.log10(Number(String(R).slice(0,15)))+0.5*(String(R).length-15)-2*(Math.log10(Number(String(W).slice(0,15)))+String(W).length-15),Q:String(Q),T:String(T),q:String(q),L0:String(L0),common:String(common),base:base.map(String),factors:factors.map(a=>a.map(String)),ks:ks.map(String),X:X.map(a=>a.map(String)),Y:Y.map(a=>a.map(String)),A:A.map(a=>a.map(String)),B:B.map(a=>a.map(String))})
}
return out
}
console.log(JSON.stringify(experiment(),null,2));
