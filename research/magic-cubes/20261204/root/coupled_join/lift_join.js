function liftJoin(files,N=4096,trialCosetLimit=4096){
 const assert=(b,m)=>{if(!b)throw Error(m)}, mod=(x,p)=>(x%p+p)%p, mb=(x,m)=>(x%m+m)%m, range=n=>Array.from({length:n},(_,i)=>i);
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n), mv=(A,v)=>A.map(r=>dot(r,v)), trans=A=>A[0].map((_,i)=>A.map(r=>r[i]));
 const addv=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]), scale=(a,k)=>a.map(x=>x*k);
 const str=v=>v.map(String), js=x=>JSON.parse(JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v));
 const mat=s=>s.trim().slice(1,-1).split(";").map(row=>row.split(",").map(x=>BigInt(x.trim())));
 const read=p=>JSON.parse(files[p].text), forced=[11,17,29,311,317,347,353,359], extra=[307,313,331,337,349,367,373,379,383,389], gs=[];
 for(const r of [7,9,10]){
  let b=read(`base${r}.json`),j=read(`local${r}.json`),[U,Q]=files[`gram${r}.log`].text.split("\n").slice(0,2).map(mat),H=trans(j.kernel.map(v=>v.map(BigInt))),R=(r===7?j.representatives:[j.coset]).map(v=>v.map(BigInt));
  const D=BigInt(files[`base${r}.json`].text.match(/"D"\s*:\s*(\d+)/)[1]),T=U.map(row=>trans(H).map(col=>dot(row,col)));
  gs.push({r,D,G:b.ordinary,U,Q,H,R,T,S:R.map(q=>mv(U,q))})
 }
 // Finite-field arithmetic, independent of the lifting algorithm.
 function field(p){
  const inv=Array(p).fill(0);inv[1]=1;for(let a=2;a<p;a++)inv[a]=mod(-Math.floor(p/a)*inv[p%a],p);
  function add(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q;if(x===u&&mod(y+v,p)===0)return null;let m=mod((x===u?3*x*x:v-y)*inv[mod(x===u?2*y:u-x,p)],p),a=mod(m*m-x-u,p);return [a,mod(m*(x-a)-y,p)]}
  function mul(P,n){if(n<0n)return mul(P&&[P[0],mod(-P[1],p)],-n);let Q=null;while(n){if(n&1n)Q=add(Q,P);P=add(P,P);n>>=1n}return Q}
  const pB=BigInt(p);function reduce(P){let [x,y]=P.map(s=>{let [n,d="1"]=s.split("/");return [Number(mb(BigInt(n),pB)),Number(mb(BigInt(d),pB))]});if(!x[1]){assert(!y[1],"asymmetric pole");return null}assert(y[1],"asymmetric pole");return [mod(x[0]*inv[x[1]],p),mod(y[0]*inv[y[1]],p)]}
  function ratio(P,d){if(!P)return p-1;let a=mod(36*d+P[1],p),b=mod(36*d-P[1],p);assert(a||b,"projective pair");return b?mod(a*inv[b],p):p}
  function need(a,b){if(a===0&&b===p||a===p&&b===0)return -1;if(a===0||b===0)return p;if(a===p||b===p)return 0;return inv[a*b%p]}
  function ok(a,b,c){let pair=x=>x===p?[1,0]:[x,1];let [u,v,w]=[a,b,c].map(pair);return mod(u[0]*v[0]*w[0]-u[1]*v[1]*w[1],p)===0}
  function lin(G,v){let P=null;for(let i=0;i<G.length;i++)P=add(P,mul(G[i],v[i]));return P}
  return {p,inv,add,mul,reduce,ratio,need,ok,lin}
 }
 const F=forced.map(field),X=extra.map(field);
 // For p=2 mod 3, the cubic map is bijective and E(F_p) has p+1
 // points. Rather than assume cyclicity, exhibit and verify an entire cycle.
 function cyc(f,g){
  const p=f.p,d=Number(g.D%BigInt(p));assert(d&&p%3===2,"not good supersingular prime");
  let roots=Array(p).fill(-1);for(let x=0;x<p;x++){let t=x*x%p*x%p;assert(roots[t]===-1,"cube map not injective");roots[t]=x}
  const pts=range(p).map(y=>[roots[mod(y*y+432*d*d,p)],y]);
  let gen=null,cycle=null;
  for(const P of pts){let A=null,C=[null];for(let i=1;i<=p+1;i++){A=f.add(A,P);if(A===null)break;C.push(A)}if(C.length===p+1){gen=P;cycle=C;break}}
  assert(cycle&&cycle.length===p+1,"no cyclic generator");
  const dict=new Map(cycle.map((P,i)=>[P?P.join(","):"O",i]));assert(dict.size===p+1,"cycle repeats");
  const ratios=cycle.map(P=>f.ratio(P,d)),rlog=new Map(ratios.map((x,i)=>[x,i]));assert(rlog.size===p+1,"ratio map not bijective");
  const logs=g.G.map(P=>{let Q=f.reduce(P),k=dict.get(Q?Q.join(","):"O");assert(k!==undefined,"generator outside cycle");return BigInt(k)});
  const a=trans(g.T).map(col=>dot(logs,col)),bias=g.S.map(v=>dot(logs,v));
  return {p,m:BigInt(p+1),d,gen,ratios,rlog,logs,a,bias}
 }
 const C=gs.map(g=>F.map(f=>cyc(f,g)));
 // Exact sequential congruence intersection. A unimodular column operation
 // turns the current row into (g,0,...); solving its first coordinate
 // and multiplying that column by m/gcd(g,m) gives the full new lattice.
 function egcd(a,b){let x=1n,y=0n,u=0n,v=1n;while(b){let q=a/b;[a,b]=[b,a-q*b];[x,u]=[u,x-q*u];[y,v]=[v,y-q*v]}return a<0n?[-a,-x,-y]:[a,x,y]}
 function gram(B,metric=null){
  let V=B.map(b=>b.map(Number)),S=[],mu=[],norm=[];
  const ip=metric??((a,b)=>a.reduce((t,x,i)=>t+x*b[i],0));
  for(let i=0;i<V.length;i++){let w=V[i].slice(),r=[];for(let j=0;j<i;j++){let t=ip(V[i],S[j])/norm[j];r.push(t);for(let k=0;k<w.length;k++)w[k]-=t*S[j][k]}let n=ip(w,w);assert(n>0&&Number.isFinite(n),"unstable Gram");S.push(w);mu.push(r);norm.push(n)}
  return {S,mu,norm,ip}
 }
 function lll(B){
  B=B.map(v=>v.slice());let k=1,iterations=0;
  while(k<B.length){assert(++iterations<10000,"LLL iteration limit");let G=gram(B);
   for(let j=k-1;j>=0;j--){let q=Math.round(G.mu[k][j]);assert(Number.isSafeInteger(q),"LLL unsafe rounding");if(q){B[k]=addv(B[k],B[j],-BigInt(q));G=gram(B)}}
   if(G.norm[k]>=(0.75-G.mu[k][k-1]**2)*G.norm[k-1])k++;else{[B[k],B[k-1]]=[B[k-1],B[k]];k=Math.max(1,k-1)}
  }
  return B
 }
 function det(A){
  A=A.map(v=>v.slice());let d=1n,s=1n,n=A.length;
  for(let k=0;k<n-1;k++){let j=k;while(j<n&&!A[j][k])j++;assert(j<n,"singular lattice");if(j!==k){[A[k],A[j]]=[A[j],A[k]];s=-s}let a=A[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let x=A[i][j]*a-A[i][k]*A[k][j];assert(x%d===0n,"nonexact determinant");A[i][j]=x/d}for(let i=k+1;i<n;i++)A[i][k]=0n;d=a}
  let t=s*A[n-1][n-1];return t<0n?-t:t
 }
 const cache=new Map();
 function make(mask){
  if(cache.has(mask))return cache.get(mask);
  let B=range(7).map(i=>range(7).map(j=>i===j?1n:0n)),steps=[],index=1n;
  for(let k=0;k<forced.length;k++)if(mask>>k&1){
   const {m,a}=C[0][k];let r=B.map(col=>mb(dot(a,col),m));
   for(let j=1;j<7;j++)if(r[j]){let [g,s,t]=egcd(r[0],r[j]),x=r[0],y=r[j],u=B[0],v=B[j];B[0]=addv(scale(u,s),v,t);B[j]=addv(scale(u,-y/g),v,x/g);r[0]=g;r[j]=0n}
   let [h,inv]=egcd(r[0],m),period=m/h;
   // inv returned by egcd(g,m) is the inverse of g/h mod m/h.
   steps.push({k,m,a,h,period,inv,col:B[0].slice()});B[0]=scale(B[0],period);index*=period;B=lll(B);
   for(let u of B)for(const st of steps)assert(mb(dot(st.a,u),st.m)===0n,"kernel constraint");
  }
  assert(det(B)===index,"index mismatch");
  const obj={mask,steps,B,index};cache.set(mask,obj);return obj
 }
 function solve(K,j,targets){
  let z=range(7).map(()=>0n);
  for(const st of K.steps){let rhs=mb(BigInt(targets[st.k])-C[0][st.k].bias[j]-dot(st.a,z),st.m);if(rhs%st.h)return null;let t=mb(rhs/st.h*st.inv,st.period);z=addv(z,st.col,t)}
  return z
 }
 // Babai shortening is a heuristic only; exact membership is verified
 // after shortening. Metric is the recorded native height form.
 const H=gs[0].H,Q=gs[0].Q,Qn=Q.map(r=>r.map(x=>Number(x)/1e6));
 const ip=(a,b)=>a.reduce((s,x,i)=>s+x*Qn[i].reduce((t,q,j)=>t+q*b[j],0),0);
 function shorten(K,z,j){
  let B=K.B.map(v=>mv(H,v)),G=gram(B,ip),w=addv(mv(H,z),gs[0].R[j]).map(x=>-Number(x));
  for(let k=6;k>=0;k--){let t=Math.round(ip(w,G.S[k])/G.norm[k]);assert(Number.isSafeInteger(t),"unsafe Babai");z=addv(z,K.B[k],BigInt(t));for(let i=0;i<7;i++)w[i]-=t*Number(B[k][i])}
  return z
 }
 function makePoint(g,j,z){let q=addv(g.R[j],mv(g.H,z)),v=mv(g.U,q),h=dot(q,mv(g.Q,q));return {j,z,q,v,h}}
 function ratioAt(g,P,k){const c=C[g][k];return c.ratios[Number(mb(dot(c.logs,P.v),c.m))]}
 function extraAt(g,P,k){let f=X[k],d=Number(gs[g].D%BigInt(f.p));assert(d,"bad extra prime");return f.ratio(f.lin(gs[g].G.map(f.reduce),P.v),d)}
 const obs=read("triad_image.json").obstructions;
 function oldPass(rows){for(const o of obs){let labs=rows.map((P,i)=>{let ax=o.axes[i],l=0;for(let k=0;k<P.v.length;k++)for(let t=Number(mb(P.v[k],BigInt(o.m)));t>0;t--)l=ax.addition_table[l][ax.generator_labels[k]];return l});if(o.forbidden.some(b=>b.every((x,i)=>x===labs[i])))return false}return true}
 // Reproduce exact sample lists from the first joined search. Then take
 // its five surviving pair controls and another deterministic pair sample.
 let seed=0x91e4025b;function draw(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
 const lists=gs.map(g=>{let A=[],seen=new Set();while(A.length<N){let j=draw(g.R.length),z=range(g.r).map(()=>BigInt(draw(5)-2)),key=j+":"+z.join(",");if(seen.has(key))continue;seen.add(key);let P=makePoint(g,j,z);if(g.r!==7)P.labels=F.map((_,k)=>ratioAt(gs.indexOf(g),P,k));A.push(P)}return A});
 // Synthetic positive controls: full mask, nine shifts, three exact seed vectors.
 let syntheticControls=0;
 const full=make(255);
 for(let j=0;j<9;j++)for(let t=0;t<3;t++){
   const z=range(7).map(i=>BigInt((i+2*t)%5-2));
   const targets=C[0].map(c=>Number(mb(dot(c.a,z)+c.bias[j],c.m)));
   let y=solve(full,j,targets);assert(y!==null,"synthetic compatible RHS rejected");y=shorten(full,y,j);
   for(let k=0;k<F.length;k++)assert(mb(dot(C[0][k].a,y)+C[0][k].bias[j],C[0][k].m)===BigInt(targets[k]),"synthetic lift failed");
   syntheticControls++;
 }
 // Replay prior positive controls at the four common primes. They need not
 // satisfy the four newly forced primes.
 const controls=read("audit.json").positive_sieve_controls;
 let priorControls=0;
 for(const [i,j,k] of controls){
   const b=lists[1][j],c=lists[2][k],targets=[],z=lists[0][i],Kmask=0;
   let mask=0;for(let t=0;t<4;t++){let r=F[t].need(b.labels[t],c.labels[t]);targets.push(r<0?-1:C[0][t].rlog.get(r));if(r>=0)mask|=1<<t}
   const K=make(mask), y=solve(K,z.j,targets);assert(y!==null,"prior positive control rejected");priorControls++;
 }
 // Each individual log equation is feasible iff the target log is in
 // bias + gcd(a_1,...,a_7,p+1)Z. Precompute 9-bit coset masks for pair
 // residues and intersect them before the exact coupled lattice solve.
 const tables=F.map((f,k)=>{
   const c=C[0][k],g=c.a.reduce((d,x)=>egcd(d,x)[0],c.m),allow=Array(Number(c.m)).fill(0);
   for(let t=0;t<allow.length;t++)for(let j=0;j<9;j++)if(mb(BigInt(t)-c.bias[j],g)===0n)allow[t]|=1<<j;
   const T=Array.from({length:f.p+1},()=>new Uint16Array(f.p+1));
   for(let a=0;a<=f.p;a++)for(let b=0;b<=f.p;b++){let r=f.need(a,b);T[a][b]=r<0?511:allow[c.rlog.get(r)]}
   return {T,g:String(g)};
 });
 const pairList=[],stagePairs=F.map(()=>0),stageCosets=F.map(()=>0),pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
   const b=lists[1][i],c=lists[2][j];let mask=511;
   for(let k=0;k<F.length;k++){mask&=tables[k].T[b.labels[k]][c.labels[k]];if(!mask)break;stagePairs[k]++;stageCosets[k]+=pop(mask)}
   if(mask)pairList.push([i,j,mask]);
 }
 let preexcludedCosets=N*N*9-stageCosets[stageCosets.length-1];
  let feasible=0,failed=0,fullyConstrained=0,wildcard=0,oldCount=0,trialCount=0,extraCounts=extra.map(()=>0),bestK=-1,best=[],bestTotal=0,firstExample=null,highestExample=null,final=[];
 for(const [i,j,eligibleMask] of pairList){
  let b=lists[1][i],c=lists[2][j],targets=[],mask=0;
  for(let k=0;k<F.length;k++){let t=F[k].need(b.labels[k],c.labels[k]);targets.push(t<0?-1:C[0][k].rlog.get(t));if(t>=0)mask|=1<<k}
  const K=make(mask);if(mask===255)fullyConstrained++;else wildcard++;
  let be=null,ce=null;
  for(let j0=0;j0<9;j0++){if(!(eligibleMask>>j0&1))continue;let z=solve(K,j0,targets);if(z===null){failed++;continue}feasible++;if(feasible>trialCosetLimit)continue;z=shorten(K,z,j0);
   // Try the short representative and each adjacent lattice basis direction.
   const variants=[z,...K.B.flatMap(v=>[addv(z,v),addv(z,v,-1n)])];
   for(let iz=0;iz<variants.length;iz++){
    const a=makePoint(gs[0],j0,variants[iz]);trialCount++;
    const aa=F.map((_,k)=>ratioAt(0,a,k));for(let k=0;k<F.length;k++)assert(F[k].ok(aa[k],b.labels[k],c.labels[k]),"affine solution failed forced prime");
    const rec=()=>js({pair_indices:[i,j],coset:j0,mask,det_index:K.index,variant:iz,rows:[a,b,c].map((P,n)=>({...P,labels:n===0?aa:P.labels})),forced,old_mask_pass:oldPass([a,b,c])});
    if(!firstExample)firstExample=rec();
    if(!oldPass([a,b,c]))continue;oldCount++;
    if(!be){be=X.map((_,k)=>extraAt(1,b,k));ce=X.map((_,k)=>extraAt(2,c,k))}
    let k=0;while(k<X.length&&X[k].ok(extraAt(0,a,k),be[k],ce[k])){extraCounts[k]++;k++}
    if(k>bestK){bestK=k;best=[];bestTotal=0}if(k===bestK){bestTotal++;if(best.length<5){let e=rec();e.first_extra_failure=k<X.length?extra[k]:null;e.extra_survived=extra.slice(0,k);best.push(e)}}
    if(k===X.length)final.push(rec());
   }
  }
 }
 return js({scope:"All Cartesian pairs of two 4096-element native-lattice samples, with unrestricted rank-seven coefficients for exact simultaneous forced-prime compatibility. At most 4096 compatible cosets receive 15 heuristic representatives; no global exclusion.",N,pairs:N*N,preselected_pairs:pairList.length,preexcluded_cosets:preexcludedCosets,stage_pairs:stagePairs,stage_cosets:stageCosets,individual_gcd:tables.map(x=>x.g),synthetic_controls:syntheticControls,prior_controls:priorControls,trial_coset_limit:trialCosetLimit,seed:"original sample seed 0x91e4025b",forced,extra,cyclic_generators:C.map(A=>A.map(c=>({p:c.p,gen:c.gen,order:Number(c.m),ordinary_logs:c.logs}))),fully_constrained_pairs:fullyConstrained,wildcard_pairs:wildcard,compatible_cosets:feasible,incompatible_cosets:failed,coset_accounting_complete:preexcludedCosets+failed+feasible===N*N*9,representatives_tested:trialCount,old_mask_pass:oldCount,extra_stage_counts:extraCounts,firstExample,best_extra_prefix:bestK,best_count:bestTotal,best,final,kernels:[...cache.values()].map(K=>({mask:K.mask,index:K.index,basis_columns:K.B,steps:K.steps.map(({k,m,h,period})=>({p:forced[k],m,h,period}))})),input_blobs:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,v.blob]))})
}
