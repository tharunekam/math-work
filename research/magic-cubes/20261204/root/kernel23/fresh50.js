function fresh50(files,J,previous,fresh){
const assert=(v,s)=>{if(!v)throw Error(s)},R=n=>Array.from({length:n},(_,i)=>i),mod=(x,p)=>(x%p+p)%p,mb=(x,m)=>(x%m+m)%m, key=P=>P===null?"O":P.join(","),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),mat=s=>s.slice(1,-1).split(";").map(v=>v.split(",").map(x=>BigInt(x.trim()))),lin=(v,B)=>R(B[0].length).map(i=>v.reduce((s,x,j)=>s+x*B[j][i],0n));
const gs=[7,9,10].map((n,a)=>{let U=mat(files[`gram${n}.log`].split("\n")[0]),l=JSON.parse(files[`local${n}.json`]),T=l.kernel.map(v=>U.map(row=>dot(row,v.map(BigInt))));return {d:BigInt(files[`base${n}.json`].match(/"D"\s*:\s*(\d+)/)[1]),G:JSON.parse(files[`base${n}.json`]).ordinary,K:J.eleven.axes[a].native_kernel.map(v=>lin(v.map(BigInt),T))}});
function field(g,p){
const d=Number(g.d%BigInt(p)),c=mod(-432*d*d,p),pw=(a,n)=>{let z=1;while(n){if(n&1)z=z*a%p;a=a*a%p;n>>=1}return z},inv=a=>{assert(a,"inverse zero");return pw(a,p-2)};
let curve=[null];for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(mod(y*y-x*x*x-c,p)===0)curve.push([x,y]);
const index=new Map(curve.map((P,i)=>[key(P),i])),add=(P,Q)=>{if(P===null)return Q;if(Q===null)return P;let [x,y]=P,[u,v]=Q;if(x===u&&mod(y+v,p)===0)return null;let m=x===u?mod(3*x*x*inv(mod(2*y,p)),p):mod((v-y)*inv(mod(u-x,p)),p),xx=mod(m*m-x-u,p),yy=mod(m*(x-xx)-y,p),S=[xx,yy];assert(index.has(key(S)),"on curve");return S};
const N=curve.length,G=g.G.map(P=>{let z=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});return z[0][1]===0?(assert(z[1][1]===0,"pole"),null):z.map(([a,b])=>mod(a*inv(b),p))});
const tables=G.map(P=>{let a=[null];for(let i=1;i<=N;i++)a.push(add(a[i-1],P));assert(a[N]===null,"Lagrange");return a});
const ev=v=>v.reduce((P,n,i)=>add(P,tables[i][Number(mb(BigInt(n),BigInt(N)))]),null),ratio=P=>P===null?[p-1,1]:[mod(36*d+P[1],p),mod(36*d-P[1],p)];
function sub(K){let H=K.map(ev),L=[null],seen=new Set(["O"]);for(let i=0;i<L.length;i++)for(let h of H){let P=add(L[i],h);if(!seen.has(key(P))){L.push(P);seen.add(key(P))}}return L}
function quotient(K){let H=sub(K),cosets=[],ids=new Map();for(let P of curve){if(ids.has(key(P)))continue;let L=H.map(Q=>add(P,Q));L.forEach(Q=>{assert(!ids.has(key(Q)),"coset overlap");ids.set(key(Q),cosets.length)});cosets.push(L.map(ratio))}assert(ids.size===N,"coset partition");return {H,cosets,ids}}
return {p,N,ev,add,ratio,sub,quotient};
}
return (function freshScreen(gs,field,previous,fresh,mod,key,assert){
const good=(a,b,c,p)=>mod(a[0]*b[0]*c[0]-a[1]*b[1]*c[1],p)===0;
function count(L,p){const pow=(a,n)=>{let b=1;while(n){if(n&1)b=b*a%p;a=a*a%p;n>>=1}return b};let inv=Array(p).fill(0);for(let a=1;a<p;a++)inv[a]=pow(a,p-2);let O=L.map(A=>A.map(([a,b])=>b?a*inv[b]%p:p)),C=Array(p+1).fill(0);for(let c of O[2])C[c]++;let n=0;for(let a of O[0])for(let b of O[1])n+=a===0&&b===p||a===p&&b===0?O[2].length:C[a===0||b===0?p:a===p||b===p?0:inv[a*b%p]];return n}
let samples=previous.survivors.map(s=>({...s,freshBad:[]})),stats=[];
for(let p of fresh){let F=gs.map(g=>field(g,p)),Q=F.map((f,a)=>f.quotient(gs[a].K)),cache=new Map(),n=0,zeros=[];
for(let s of samples){let label=F.map((f,a)=>Q[a].ids.get(key(f.ev(s.coefficients[a])))),k=label.join(",");if(!cache.has(k)){let L=Q.map((q,a)=>q.cosets[label[a]]),c=count(L,p);if(!c){let z=0;for(let a of L[0])for(let b of L[1])for(let c of L[2])if(good(a,b,c,p))z++;assert(!z,"independent zero check");zeros.push(label)}cache.set(k,c)}if(!cache.get(k)){s.freshBad.push(p);n++}}
stats.push({p,imageSizes:Q.map(q=>q.H.length),groupOrders:F.map(f=>f.N),excluded:n,uniqueLabelTests:cache.size,zeroLabels:zeros});
}
let survivors=samples.filter(s=>!s.freshBad.length);
return {scope:"All-height conditional exclusions for 307 marked eleven-prime point configurations surviving prior spare-prime tests; additional good primes <=499, independently directly verify each zero.",fresh,stats,screened:samples.length,remaining:survivors.length,survivors,excluded:samples.filter(s=>s.freshBad.length).map(s=>({coset:s.coset,targets:s.targets,freshBad:s.freshBad}))};
})(gs,field,previous,fresh,mod,key,assert);
}
