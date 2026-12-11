function fourAxisReplay(){
const assert=(v,s)=>{if(!v)throw Error(s)},abs=x=>x<0n?-x:x,mod=(x,m)=>(x%m+m)%m,N=([x,y])=>x*x+y*y,conj=([x,y])=>[x,-y],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],sub=([x,y],[u,v])=>[x-u,y-v],key=x=>x.join(","),orbit=z=>z.map(abs).sort((a,b)=>a<b?-1:a>b?1:0).join(",");
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function inv(a,m){let r=m,s=mod(a,m),u=0n,v=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}assert(r===1n,"inverse");return mod(u,m)}
function prime(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true}
const inputs=[
[4,1,[[4,1],[2,3],[8,5]]],
[8,2,[[2,-1],[3,2],[1,130]]],
[12,2,[[2,1],[5,-2],[-1,6],[47,-8]]],
[16,1,[[16,1],[1,4],[121,30]]],
[20,1,[[20,1],[1,2],[14,-1],[22,13]]],
[24,1,[[24,1],[11,14],[51,40]]],
[28,2,[[2,-1],[11,6],[1,1570]]],
[40,1,[[40,1],[1,2],[5,2],[265,22]]],
[44,2,[[3,-2],[10,7],[2,5],[668,267]]],
[48,2,[[2,-1],[19,10],[2,3],[16,1],[69,40]]],
[100,2,[[8,3],[11,-4],[-2,1],[3,-2],[2154,-1231]]],
[200,3,[[2,3],[4,-1],[10,-9],[1,2],[10,-1],[3010,1901]]],
[400,1,[[400,1],[1,2],[16,-9],[43,28],[140,59]]]
];
const cases=inputs.map(([c0,split,raw])=>{
let c=BigInt(c0),H=c*c+1n,b=2n*H,E=b*b+1n,Q=H*E,t=c/2n,lambda=E*t,fs=raw.map(z=>z.map(BigInt)),ps=fs.map(N),m=1<<fs.length,all=m-1,dm=all^((1<<split)-1),L=3,n=L*m;
assert(new Set(ps.map(String)).size===ps.length&&ps.every(p=>p%4n===1n&&prime(p)),"distinct split primes");
assert(key(fs.slice(0,split).reduce(mul,[1n,0n]))===key([c,1n])&&key(fs.slice(split).reduce(mul,[1n,0n]))===key([1n,b]),"exact block units");
const axes=Array.from({length:m},(_,h)=>{let f=fs.map((z,i)=>h>>i&1?conj(z):z),U=f.reduce(mul,[1n,0n]);let r=mod(f.reduce((s,z,i)=>s+z[0]*inv(z[1],ps[i])*(Q/ps[i])*inv(Q/ps[i],ps[i]),0n),Q);if(r%2n)r+=Q;if(r>Q)r-=2n*Q;assert(N(U)===Q,"axis norm");return {U,r}});
let x=2n*lambda+2n*b*c*lambda-b,y=2n*lambda-2n*b*c*lambda+b,sp=new Map([[0,x],[dm,y],[all,-x],[all^dm,-y]]);
let bases=axes.map((a,h)=>sp.has(h)?sp.get(h):a.r);for(let [h,v] of sp)assert(mod(v-axes[h].r,2n*Q)===0n,"special CRT");
let ctrl=bases.slice();ctrl[dm]+=6n*Q;ctrl[all^dm]-=6n*Q;
let Z=[[0n,lambda],[0n,2n*H]],j=1n;while(Z.length<n){if(gcd(j*j+j**4n,E)===1n)Z.push([2n*H*j,2n*H*j*j],[-2n*H*j,2n*H*j*j]);j++}
const B=Z.map(([u,v])=>[Q*u,Q*v]);
function evalMask(bs){
let A=axes.flatMap((a,h)=>[-1n,0n,1n].map(k=>mul(a.U,[bs[h]+2n*Q*k,1n])));assert(new Set([...A,...B].map(key)).size===2*n,"disjoint");
let set=new Set(A.map(key));assert(A.every(([u,v])=>set.has(key([-u,v])))&&A.every(([u])=>u!==0n),"free reflection");
let rad=[...A,...B].map(N).reduce((a,b)=>a>b?a:b,0n),G=0n,counts=new Map(),maxPin=0,pin0=[],primeChecks=0,scalarChecks=0;
for(let i=0;i<B.length;i++){let local=new Map(),seenAxis=new Set();for(let j=0;j<A.length;j++){let h=Math.floor(j/3),s=bs[h]+2n*Q*BigInt(j%3-1),w=sub([s,1n],mul(conj(axes[h].U),Z[i])),raw=N(sub(A[j],B[i])),d=N(w);assert(raw===Q*d,"raw residual");assert(gcd(d,Q)===(i===0?E:H),"support");for(let p of ps){assert(d%p===0n?Z[i][0]%p===0n&&Z[i][1]%p===0n:N(Z[i])%p!==0n,"zero one-sided mass");primeChecks++}G=gcd(G,d);counts.set(d,(counts.get(d)||0)+1);let li=local.get(d)||[];li.push(j);local.set(d,li);let tag=h+":"+d;assert(!seenAxis.has(tag),"rational-support per-axis injectivity");seenAxis.add(tag);scalarChecks++}
for(let [d,li] of local){maxPin=Math.max(maxPin,li.length);if(i===0&&li.length>=4)pin0.push([d,li]);}}
assert(G===1n&&rad<Q**4n,"primitive/subperiod");let hist={};for(let v of counts.values())hist[v]=(hist[v]||0)+1;
return {K:counts.size,gcd:G,radiusSquared:rad,maxPin,pin0,hist,primeChecks,scalarChecks};
}
let constructed=evalMask(bases),control=evalMask(ctrl),ws=[...sp].map(([h,s])=>sub([s,1n],mul(conj(axes[h].U),Z[0]))),d=N(ws[0]);
assert(ws.every(w=>N(w)===d)&&new Set(ws.map(orbit)).size===2,"four actual equal norms, two orbits");
assert(constructed.K===n*n/2-1&&control.K===n*n/2&&constructed.radiusSquared===control.radiusSquared&&constructed.maxPin===4&&control.maxPin===2,"complete paired control result");
return {c,H,b,E,Q,primes:ps,factors:fs,n,L,bases,controlBases:ctrl,Z,designatedLabel:d,designatedAxes:[...sp.keys()],residuals:ws,constructed,control,completePairs:2*n*n};
});
return JSON.parse(JSON.stringify({cases,totals:{cases:cases.length,completePairs:cases.reduce((s,x)=>s+x.completePairs,0),primeChecks:cases.reduce((s,x)=>s+x.constructed.primeChecks+x.control.primeChecks,0),scalarChecks:cases.reduce((s,x)=>s+x.constructed.scalarChecks+x.control.scalarChecks,0)}},(_,v)=>typeof v==="bigint"?String(v):v));
}
console.log(JSON.stringify(fourAxisReplay(),null,2));
