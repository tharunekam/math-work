function audit26(files,J,prev,ext){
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
return (function auditContinuation(gs,field,prev,ext,mod,key,assert){
const o=prev.output.find(o=>o.seed_passes.join(",")==="113,149"),st13=o.stages[0],last=ext.output[0].stages.at(-1);
const good=(a,b,c,p)=>mod(a[0]*b[0]*c[0]-a[1]*b[1]*c[1],p)===0;
let verified=[];
for(let p of last.fixed){let F=gs.map(g=>field(g,p)),v=F.map((f,a)=>f.ev(last.coefficients[a]));assert(good(...F.map((f,a)=>f.ratio(v[a])),p),"final point triples");assert(F.every((f,a)=>last.kernel[a].every(k=>!f.ev(k))),"final kernel");assert(!st13.fixed.includes(p)||F.every((f,a)=>key(v[a])===key(f.ev(st13.coefficients[a]))),"original points");verified.push({p,points:v,ratios:F.map((f,a)=>f.ratio(v[a]))})}
const prime=p=>{if(p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true};
function count(L,p){
const pwr=(a,n)=>{let b=1;while(n){if(n&1)b=b*a%p;a=a*a%p;n>>=1}return b};
let O=L.map(A=>A.map(([a,b])=>b?a*pwr(b,p-2)%p:p)),C=new Map();for(let c of O[2])C.set(c,(C.get(c)||0)+1);let n=0;
for(let a of O[0])for(let b of O[1]){if(a===0&&b===p||a===p&&b===0)n+=O[2].length;else n+=C.get(a===0||b===0?p:a===p||b===p?0:pwr(a*b%p,p-2))||0}return n;
}
let checks=[],bad13=[],bad26=[];
for(let p=5;p<=499;p++)if(prime(p)&&!last.fixed.includes(p)&&gs.every(g=>g.d%BigInt(p)!==0n)){
let F=gs.map(g=>field(g,p)),vals=[];
for(let s of [st13,last]){let P=F.map((f,a)=>f.ev(s.coefficients[a])),L=F.map((f,a)=>f.sub(s.kernel[a]).map(Q=>f.ratio(f.add(P[a],Q)))),n=count(L,p);
if(!n){let exact=0;for(let a of L[0])for(let b of L[1])for(let c of L[2])if(good(a,b,c,p))exact++;assert(exact===n,"direct all-height obstruction")}
vals.push({sizes:L.map(A=>A.length),count:n,actual_pass:good(...F.map((f,a)=>f.ratio(P[a])),p)})}
if(!vals[0].count)bad13.push(p);if(!vals[1].count)bad26.push(p);checks.push({p,thirteen:vals[0],twentysix:vals[1]});
}
return {scope:"Independent curve enumeration, repeated scalar multiplication and projective triple audit. Conditional on the recorded marked affine classes, no bound on coefficient heights.",verified,checks,bad13,bad26,first_actual_failure:checks.find(x=>!x.twentysix.actual_pass)?.p};
})(gs,field,prev,ext,mod,key,assert);
}
