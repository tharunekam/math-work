function multiPinReplay(input){
const abs=x=>x<0n?-x:x,mod=(x,m)=>(x%m+m)%m,N=([x,y])=>x*x+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],conj=([x,y])=>[x,-y],sub=([x,y],[u,v])=>[x-u,y-v],key=z=>z.join(","),assert=(v,s)=>{if(!v)throw Error(s)},orbit=z=>z.map(abs).sort((a,b)=>a<b?-1:a>b?1:0).join(",");
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function inv(a,m){let r=m,s=mod(a,m),u=0n,v=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}assert(r===1n,"inv");return mod(u,m)}
const configs=[[16,4],[20,4],[48,8],[100,12],[200,12],[400,20]];
const cases=configs.map(([c0,limit])=>{
const seed=input.cases.find(x=>Number(x.c)===c0);let c=BigInt(c0),H=BigInt(seed.H),E=BigInt(seed.E),b=BigInt(seed.b),Q=H*E,t=c/2n,fs=seed.factors.map(z=>z.map(BigInt)),ps=fs.map(N),m=1<<fs.length,all=m-1,dm=ps.reduce((a,p,i)=>H%p===0n?a:a|(1<<i),0),M=Math.max(1,Math.floor(Math.sqrt(c0)/2));
const axes=Array.from({length:m},(_,h)=>{let f=fs.map((g,i)=>h>>i&1?conj(g):g),U=f.reduce(mul,[1n,0n]),r=mod(f.reduce((s,g,i)=>s+g[0]*inv(g[1],ps[i])*(Q/ps[i])*inv(Q/ps[i],ps[i]),0n),Q);if(r%2n)r+=Q;if(r>Q)r-=2n*Q;return {U,r}});
let ws=[[0n,t]],ijs=[[0,0]];
for(let i=1;i<=M;i++)for(let j=1;j<=M;j++){let w=[BigInt(i)+c*BigInt(j),t-c*BigInt(i)+BigInt(j)];if(gcd(N(w),H)===1n&&ws.length<=limit){ws.push(w);ijs.push([i,j])}}
let K=ws.length-1,L=K+4,n=L*m,xx=[],yy=[],Z=[],witnesses=[];
for(let k=0;k<ws.length;k++){let [i,j]=ijs[k],z=ws[k].map(v=>v*E),al=E*(t+H*BigInt(j)),be=E*(c*t-H*BigInt(i)),x=2n*al+2n*b*be-b,y=2n*al-2n*b*be+b;
assert(key([al,be])===key(mul([c,-1n],z)),"affine basis");
assert(mod(x-axes[0].r,2n*Q)===0n&&mod(y-axes[dm].r,2n*Q)===0n,"scalar congruence");
let w=sub([x,1n],mul(conj(axes[0].U),z)),v=sub([y,1n],mul(conj(axes[dm].U),z));assert(N(w)===N(v)&&orbit(w)!==orbit(v),"actual distinct orbits");
xx.push(x);yy.push(y);witnesses.push({i,j,z,x,y,w,v,label:N(w)});Z.push(z);if(k)Z.push([-z[0],z[1]]);
}
assert(new Set(xx.map(String)).size===xx.length&&new Set(yy.map(String)).size===yy.length,"scalar distinctness");
const sch=axes.map(({r},h)=>{
let central=[r-2n*Q,r,r+2n*Q];if(h===0)return [...xx,...central];if(h===dm)return [...yy,...central];if(h===all)return [...xx.map(x=>-x),...central];if(h===(all^dm))return [...yy.map(x=>-x),...central];
let off=Array.from({length:L},(_,j)=>j-Math.floor(L/2));return off.map(j=>r+2n*Q*BigInt(j*(L%2===0&&h>(h^all)?-1:1)));
});
for(let h=0;h<m;h++)assert(sch[h].length===L&&new Set(sch[h].map(String)).size===L&&sch[h].every(x=>mod(x-axes[h].r,2n*Q)===0n),"schedules");
const ctrl=sch.map(a=>a.slice()),shift=2n*Q*BigInt(M+1);
for(let i=0;i<xx.length;i++){let x=xx[i]>0n?xx[i]-shift:xx[i]+shift;ctrl[0][i]=x;ctrl[all][i]=-x}
Z.push([0n,2n*H]);let j=1n;while(Z.length<n){if(gcd(j*j+j**4n,E)===1n)Z.push([2n*H*j,2n*H*j*j],[-2n*H*j,2n*H*j*j]);j++}
const B=Z.map(z=>z.map(v=>Q*v));assert(B.length===n,"B count");
function palette(ss){let A=axes.flatMap(({U},h)=>ss[h].map(x=>mul(U,[x,1n]))),aset=new Set(A.map(key));assert(new Set([...A,...B].map(key)).size===2*n&&A.every(([x,y])=>x!==0n&&aset.has(key([-x,y]))),"disjoint free reflection");
let counts=new Map(),G=0n,rad=0n,maxPin=0,pinCounts=[],supportChecks=0;
for(let p of [...A,...B])if(N(p)>rad)rad=N(p);
for(let i=0;i<B.length;i++){let local=new Map(),M0=i<2*K+1?E:H;for(let h=0;h<m;h++){let v=mul(conj(axes[h].U),Z[i]),sameAxis=new Set();for(let k=0;k<L;k++){let x=ss[h][k],d=N([x-v[0],1n-v[1]]);assert(Q*d===N(sub(A[h*L+k],B[i])),"raw equality");
assert(!sameAxis.has(d),"rational support injective");sameAxis.add(d);
assert(gcd(d,Q)===M0,"support");supportChecks++;G=gcd(G,d);local.set(d,(local.get(d)||0)+1);counts.set(d,(counts.get(d)||0)+1);}}
let mp=Math.max(...local.values());pinCounts.push(mp);maxPin=Math.max(maxPin,mp);}
assert(G===1n&&rad<Q**4n,"primitive subperiod");let hist={};for(let v of counts.values())hist[v]=(hist[v]||0)+1;
return {K:counts.size,gcd:G,radiusSquared:rad,maxPin,pinCounts,hist,supportChecks};}
let constructed=palette(sch),control=palette(ctrl);
assert(constructed.K===n*n/2-(K+1)&&control.K===n*n/2&&constructed.radiusSquared===control.radiusSquared&&constructed.maxPin===4&&control.maxPin===2,"exact complete palettes and equal radii");
assert(constructed.pinCounts.slice(0,2*K+1).every(v=>v>=2),"all transported pins");
return {c,H,E,b,Q,M,n,L,transportOrbits:K+1,transportPins:2*K+1,primes:ps,witnesses,schedules:sch,controlSchedules:ctrl,Z,constructed,control,completePairs:2*n*n};
});
return JSON.parse(JSON.stringify({cases,totals:{completePairs:cases.reduce((s,x)=>s+x.completePairs,0),transportOrbits:cases.reduce((s,x)=>s+x.transportOrbits,0),transportPins:cases.reduce((s,x)=>s+x.transportPins,0),supportChecks:cases.reduce((s,x)=>s+x.constructed.supportChecks+x.control.supportChecks,0)}},(_,v)=>typeof v==="bigint"?String(v):v));
}
const fs=require("fs");console.log(JSON.stringify(multiPinReplay(JSON.parse(fs.readFileSync(__dirname+"/four-axis-replay.json","utf8"))),null,2));
