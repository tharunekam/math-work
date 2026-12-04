function kernelSearch(files,J){
const assert=(x,msg)=>{if(!x)throw Error(msg)}, R=n=>Array.from({length:n},(_,i)=>i), mod=(x,p)=>(x%p+p)%p, mb=(x,m)=>(x%m+m)%m, key=P=>P?P.join(","):"O", zero=n=>R(n).map(()=>0n), unit=(n,i)=>R(n).map(j=>BigInt(i===j)), av=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]), dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n), lin=(v,B)=>v.reduce((s,x,i)=>av(s,B[i],x),zero(B[0].length)), mat=s=>s.slice(1,-1).split(";").map(v=>v.split(",").map(x=>BigInt(x.trim()))), abs=x=>x<0n?-x:x;
function det(B){let A=B.map(v=>v.slice()),n=A.length,d=1n,sign=1n;for(let k=0;k<n-1;k++){let i=A.findIndex((v,i)=>i>=k&&v[k]!==0n);if(i<0)return 0n;if(i!==k){[A[i],A[k]]=[A[k],A[i]];sign=-sign}let p=A[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let x=A[i][j]*p-A[i][k]*A[k][j];assert(x%d===0n,"Bareiss");A[i][j]=x/d}for(let i=k+1;i<n;i++)A[i][k]=0n;d=p}return sign*A[n-1][n-1]}
const axes=[7,9,10].map((n,a)=>{let base=JSON.parse(files[`base${n}.json`]),l=JSON.parse(files[`local${n}.json`]),lines=files[`gram${n}.log`].split("\n"),U=mat(lines[0]),M=mat(lines[1]),T=l.kernel.map(v=>U.map(row=>dot(row,v.map(BigInt)))),K=J.eleven.axes[a].native_kernel.map(v=>lin(v.map(BigInt),T)),S=(a===0?l.representatives:[l.coset]).map(v=>U.map(row=>dot(row,v.map(BigInt))));return {n,D:BigInt(files[`base${n}.json`].match(/"D"\s*:\s*(\d+)/)[1]),G:base.ordinary,T,K,S,M,score(v){return dot(v,M.map(row=>dot(row,v)))}}});
function field(p,g){let d=Number(g.D%BigInt(p));assert(d&&p>3,"bad p");let inv=Array(p).fill(0);inv[1]=1;for(let i=2;i<p;i++)inv[i]=mod(-Math.floor(p/i)*inv[p%i],p);const add=(P,Q)=>{if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q;if(x===u&&mod(y+v,p)===0)return null;let slope=mod((x===u?3*x*x:v-y)*inv[mod(x===u?2*y:u-x,p)],p),z=mod(slope*slope-x-u,p);return[z,mod(slope*(x-z)-y,p)]};const mul=(P,n)=>{if(n<0n)return mul(P&&[P[0],mod(-P[1],p)],-n);let Q=null;while(n){if(n&1n)Q=add(Q,P);P=add(P,P);n>>=1n}return Q};let G=g.G.map(P=>{let v=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!v[0][1]){assert(!v[1][1],"pole");return null}assert(v[1][1],"pole");let Q=v.map(([a,b])=>mod(a*inv[b],p));assert(mod(Q[1]**2-Q[0]**3+432*d*d,p)===0,"curve");return Q});const evalv=v=>v.reduce((s,x,i)=>add(s,mul(G[i],x)),null),ratio=P=>{if(!P)return p-1;let a=mod(36*d+P[1],p),b=mod(36*d-P[1],p);assert(a||b,"ratio");return b?mod(a*inv[b],p):p};return {p,add,mul,evalv,ratio,inv}}
const all=[...new Set([...J.eleven.primes,...J.eleven.results[0].extra])],F=new Map(all.map(p=>[p,axes.map(g=>field(p,g))]));
const ok=(v,p)=>{let q=v.map(x=>x===p?[1,0]:[x,1]);return mod(q[0][0]*q[1][0]*q[2][0]-q[0][1]*q[1][1]*q[2][1],p)===0},passing=V=>all.filter(p=>ok(F.get(p).map((f,i)=>f.ratio(f.evalv(V[i]))),p));
function reducer(B,g){
const n=B.length,M=g.M.map(v=>v.map(x=>Number(x)/1e7)),ip=(a,b)=>a.reduce((s,x,i)=>s+x*M[i].reduce((t,y,j)=>t+y*b[j],0),0);
let A=B.map(v=>v.slice()),mu,star,norm;
function gs(){mu=[];star=[];norm=[];for(let i=0;i<n;i++){let v=A[i].map(Number),w=v.slice(),m=[];for(let j=0;j<i;j++){m[j]=ip(v,star[j])/norm[j];w=w.map((x,k)=>x-m[j]*star[j][k])}mu.push(m);star.push(w);norm.push(ip(w,w));assert(Number.isFinite(norm[i])&&norm[i]>0,"positive Gram-Schmidt")}}
gs();let k=1,iterations=0;while(k<n){assert(++iterations<20000,"LLL limit");for(let j=k-1;j>=0;j--){let q=Math.round(mu[k][j]);assert(Number.isSafeInteger(q),"LLL round");if(q){A[k]=av(A[k],A[j],-BigInt(q));gs()}}if(norm[k]>=(.75-mu[k][k-1]**2)*norm[k-1])k++;else{[A[k],A[k-1]]=[A[k-1],A[k]];gs();k=Math.max(1,k-1)}}
assert(abs(det(A))===abs(det(B)),"LLL determinant");
function center(v){let w=v.slice();for(let i=n-1;i>=0;i--){let q=Math.round(ip(w.map(Number),star[i])/norm[i]);assert(Number.isSafeInteger(q),"center");w=av(w,A[i],-BigInt(q))}if(g.score(w)>g.score(v))w=v.slice();let score=g.score(w);for(let pass=0;pass<5;pass++){let old=score;for(let i=0;i<n;i++)for(let s of [-1n,1n]){let q=av(w,A[i],s),z=g.score(q);if(z<score){w=q;score=z}}if(old===score)break}return {v:w,score}}
return {B:A,center,iterations};
}
// Exact successive subgroup expansion: each relation is the first multiple
// of the new generator in the already enumerated subgroup. Determinant
// equals the product of the relative orders. Independently BFS the image.
function restrict(B,f,g){
let n=B.length,H=B.map(v=>f.evalv(v)),L=new Map([["O",{P:null,c:zero(n)}]]),rels=[],orders=[];
for(let j=0;j<n;j++){let Q=H[j],P=Q,k=1;while(!L.has(key(P))){P=f.add(P,Q);assert(++k<=2*f.p+1,"order")}let v=av(zero(n),unit(n,j),BigInt(k));v=av(v,L.get(key(P)).c,-1n);rels.push(v);orders.push(k);let old=[...L.values()];P=null;for(let t=1;t<k;t++){P=f.add(P,Q);for(let a of old){let b=f.add(a.P,P),s=key(b);assert(!L.has(s),"relative subgroup collision");L.set(s,{P:b,c:av(a.c,unit(n,j),BigInt(t))})}}}
let C=rels.map(v=>lin(v,B));assert(abs(det(C))===abs(det(B))*BigInt(L.size),"index");assert(C.every(v=>!f.evalv(v)),"kernel");
let bfs=[null],seen=new Set(["O"]);for(let i=0;i<bfs.length;i++)for(let Q of H){let P=f.add(bfs[i],Q),s=key(P);if(!seen.has(s)){seen.add(s);bfs.push(P)}}assert(seen.size===L.size&&[...seen].every(s=>L.has(s)),"independent image");
let red=reducer(C,g);assert(red.B.every(v=>!f.evalv(v)),"reduced kernel");return {L,C:red.B,center:red.center,orders,index:L.size};
}
const top=J.eleven.results.flatMap(a=>a.samples.filter(s=>s.passes.length>=2).map(s=>({coset:a.coset,...s})));
assert(top.length===6,"six seeds");let output=[];
for(let seed of top){
let initial=seed.coeffs.map(c=>c.ordinary.map(BigInt)),V=initial.map(v=>v.slice()),fixed=[...J.eleven.primes,...seed.passes],K=axes.map(g=>reducer(g.K,g).B);
for(let a=0;a<3;a++){assert(J.eleven.primes.every(p=>K[a].every(v=>!F.get(p)[a].evalv(v))),"base kernel");assert(initial[a].every((v,i)=>v===lin(seed.coeffs[a].native.map(BigInt),axes[a].T)[i]+axes[a].S[a===0?seed.coset:0][i]),"native lift");for(let p of seed.passes)K[a]=restrict(K[a],F.get(p)[a],axes[a]).C}
let old=V.map((v,a)=>axes[a].score(v));V=V.map((v,a)=>reducer(K[a],axes[a]).center(v).v);
function preserve(A,B,ps){return ps.every(p=>F.get(p).every((f,a)=>key(f.evalv(A[a]))===key(f.evalv(B[a]))))}
assert(preserve(initial,V,fixed),"initial centering preservation");
let stages=[{fixed:fixed.slice(),initial_score:old,centered_score:V.map((v,a)=>axes[a].score(v)),coefficients:V.map(v=>v.slice()),kernel:K.map(B=>B.map(v=>v.slice())),passes:passing(V)}];
for(let step=0;step<4;step++){
let candidates=all.filter(p=>!fixed.includes(p)),trials=[],best=null;
for(let p of candidates.slice(0,4)){
let fs=F.get(p),Q=axes.map((g,a)=>restrict(K[a],fs[a],g)),O=Q.map((q,a)=>{let f=fs[a],base=f.evalv(V[a]);return [...q.L.values()].map(t=>{let w=av(V[a],lin(t.c,K[a])),z=q.center(w),P=f.add(base,t.P);assert(key(f.evalv(z.v))===key(P),"point lift");return {...z,P,r:f.ratio(P)}})});
let count=0,bestP=null,third=new Map();
for(let c of O[2]){let t=third.get(c.r)||[];t.push(c);third.set(c.r,t)}
for(let a of O[0])for(let b of O[1]){let rs=(a.r===0&&b.r===p)||(a.r===p&&b.r===0)?O[2]:third.get(a.r===0||b.r===0?p:a.r===p||b.r===p?0:fs[0].inv[a.r*b.r%p])||[];for(let c of rs){count++;let score=a.score+b.score+c.score;if(!bestP||score<bestP.score)bestP={score,V:[a.v,b.v,c.v]}}}
let check=0;for(let a of O[0])for(let b of O[1])for(let c of O[2])if(ok([a.r,b.r,c.r],p))check++;assert(count===check,"direct triple enumeration");
trials.push({p,indices:Q.map(q=>q.index),relative_orders:Q.map(q=>q.orders),triples:count,best_score:bestP?.score??null});
if(bestP&&(!best||bestP.score<best.score))best={...bestP,p,K:Q.map(q=>q.C)};
}
if(!best){stages.push({trials,stopped:"no compatible triple in the tested primes"});break}
assert(preserve(V,best.V,fixed),"preservation");let pv=passing(best.V);assert([...fixed,best.p].every(p=>pv.includes(p)),"all fixed pass");V=best.V;K=best.K;fixed.push(best.p);assert(fixed.every(p=>F.get(p).every((f,a)=>K[a].every(v=>!f.evalv(v)))),"full updated kernel");
stages.push({selected:best.p,trials,fixed:fixed.slice(),score:V.map((v,a)=>axes[a].score(v)),coefficients:V.map(v=>v.slice()),kernel:K.map(B=>B.map(v=>v.slice())),passes:pv});
}
output.push({coset:seed.coset,seed_targets:seed.targets,seed_passes:seed.passes,initial,stages});
}
return JSON.parse(JSON.stringify({scope:"Fixed rank-26 surface: exact finite subgroup kernel lifts; Gram surrogate heuristic, not a rational row or global obstruction.",inputs:J.inputs,seed_blob:"4b76ea14e0834ce72b71ee41da4eb61269e5121a",primes:all,output},(_,v)=>typeof v==="bigint"?String(v):v));
}
