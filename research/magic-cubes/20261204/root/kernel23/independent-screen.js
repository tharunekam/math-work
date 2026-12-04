function independentScreen(files,J,previous){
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
const primes=previous.primes,Fs=new Map(primes.map(p=>[p,gs.map(g=>field(g,p))]));
const good=(a,b,c,p)=>mod(a[0]*b[0]*c[0]-a[1]*b[1]*c[1],p)===0;
const count=(A,B,C,p)=>{let n=0;for(let a of A)for(let b of B)for(let c of C)if(good(a,b,c,p))n++;return n};
let audit=[];
for(let o of previous.output){let init=o.initial,st0=o.stages[0],last=o.stages.at(-1),first=o.stages[1];let bad=[];
for(let s of o.stages.filter(s=>s.fixed)){let v=s.coefficients,ps=primes.filter(p=>good(...Fs.get(p).map((f,a)=>f.ratio(f.ev(v[a]))),p));assert(JSON.stringify(ps)===JSON.stringify(s.passes),"stage passes audit");assert(st0.fixed.every(p=>Fs.get(p).every((f,a)=>key(f.ev(v[a]))===key(f.ev(init[a])))),"same fixed points")}
for(let p of primes.filter(p=>!st0.fixed.includes(p))){let F=Fs.get(p),L=F.map((f,a)=>f.sub(st0.kernel[a]).map(Q=>f.ratio(f.add(f.ev(st0.coefficients[a]),Q)))),n=count(...L,p);let prior=first.trials.find(t=>t.p===p);if(prior)assert(prior.triples===n,"exact independent triple count");if(!n)bad.push(p)}
audit.push({coset:o.coset,seed:o.seed_passes,bad_primes_preserving_thirteen:bad,final_passes:last.passes});
}
const extra=primes.filter(p=>!J.eleven.primes.includes(p)),Q=new Map(extra.map(p=>[p,Fs.get(p).map((f,a)=>f.quotient(gs[a].K))])),cache=new Map(),stats=extra.map(p=>({p,image_sizes:Q.get(p).map(q=>q.H.length),group_orders:Fs.get(p).map(f=>f.N),excluded:0})),samples=[];
for(let co of J.eleven.results)for(let s of co.samples){let v=s.coeffs.map(c=>c.ordinary),bad=[],labels={};for(let p of extra){let q=Q.get(p),lab=Fs.get(p).map((f,a)=>q[a].ids.get(key(f.ev(v[a]))));assert(lab.every(x=>x!==undefined),"label");labels[p]=lab;let id=p+":"+lab.join(",");if(!cache.has(id))cache.set(id,count(...q.map((q,a)=>q.cosets[lab[a]]),p));if(!cache.get(id)){bad.push(p);stats.find(t=>t.p===p).excluded++}}samples.push({coset:co.coset,targets:s.targets,coefficients:v,bad,labels})}
let survivors=samples.filter(s=>!s.bad.length);
return {scope:"Independent field arithmetic and direct triple enumeration; all 576 archived eleven-prime affine classes screened without coefficient height limits at each spare prime separately. Not a global exclusion.",audit,stats,unique_label_tests:cache.size,screened:samples.length,survivors,excluded:samples.filter(s=>s.bad.length).map(s=>({coset:s.coset,targets:s.targets,bad:s.bad})),histogram:Object.fromEntries(R(extra.length+1).map(i=>[i,samples.filter(s=>s.bad.length===i).length]))};
}
