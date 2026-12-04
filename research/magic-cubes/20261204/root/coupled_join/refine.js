function refineJoin(files,N=4096){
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
  // Build the full surviving affine lattice for each compatible pair/coset.
 let feasible=0,failed=0,active=[];
 for(const [i,j,eligibleMask] of pairList){
   let b=lists[1][i],c=lists[2][j],targets=[],mask=0;
   for(let k=0;k<F.length;k++){let t=F[k].need(b.labels[k],c.labels[k]);targets.push(t<0?-1:C[0][k].rlog.get(t));if(t>=0)mask|=1<<k}
   const K=make(mask);
   for(let j0=0;j0<9;j0++)if(eligibleMask>>j0&1){
     let z=solve(K,j0,targets);if(z===null){failed++;continue}feasible++;z=shorten(K,z,j0);
     const a=makePoint(gs[0],j0,z);
     for(let k=0;k<F.length;k++)assert(F[k].ok(ratioAt(0,a,k),b.labels[k],c.labels[k]),"initial affine compatibility");
     active.push({i,j,j0,mask,z,B:K.B,lineage:[feasible-1]});
   }
 }
 assert(feasible===808&&failed===5078&&preexcludedCosets+failed+feasible===N*N*9,"initial count mismatch");
 // For an arbitrary good prime, a group generated by P_1,...,P_r
 // has a normal form with digits 0<=d_i<n_i, where n_i is the first
 // multiple of P_i in the subgroup generated by the preceding points.
 // The relations n_i e_i - w_i give the exact kernel, with determinant
 // product n_i. No cyclicity assumption is needed.
 const pointKey=P=>P?P.join(","):"O";
 const zero=()=>range(7).map(()=>0n);
 const neg=(P,f)=>P&&[P[0],mod(-P[1],f.p)];
 const linComb=(B,w)=>w.reduce((z,k,i)=>addv(z,B[i],k),zero());
 const Bkey=B=>B.map(v=>v.join(",")).join(";");
 const fresh=[];
 for(let k=0;k<X.length;k++){
   const f=X[k],p=f.p,ds=gs.map(g=>Number(g.D%BigInt(p)));assert(ds.every(Boolean),"bad extra prime");
   const G=gs.map(g=>g.G.map(f.reduce));
   const native=trans(gs[0].T).map(v=>f.lin(G[0],v)),shift=gs[0].S.map(v=>f.lin(G[0],v));
   const byRatio=Array.from({length:p+1},()=>[]);byRatio[p-1].push(null);
   // Enumerate the entire curve independently by all x and square roots.
   let ys=Array.from({length:p},()=>[]);for(let y=0;y<p;y++)ys[y*y%p].push(y);
   let all=1;
   for(let x=0;x<p;x++)for(let y of ys[mod(x*x*x-432*ds[0]*ds[0],p)]){byRatio[f.ratio([x,y],ds[0])].push([x,y]);all++}
   const bLabs=lists[1].map(P=>f.ratio(f.lin(G[1],P.v),ds[1])),cLabs=lists[2].map(P=>f.ratio(f.lin(G[2],P.v),ds[2]));
   fresh.push({f,p,ds,G,native,shift,byRatio,all,bLabs,cLabs,kernels:new Map()});
 }
 function subgroup(B,D){
   const key=Bkey(B);if(D.kernels.has(key))return D.kernels.get(key);
   const f=D.f,gens=B.map(v=>f.lin(D.native,v));
   let entries=[{P:null,w:zero()}],dict=new Map([["O",entries[0]]]),rel=[],orders=[];
   for(let i=0;i<7;i++){
     let P=null,n=0;
     do{P=f.add(P,gens[i]);n++;assert(n<=D.all,"order exceeds full curve")}while(!dict.has(pointKey(P)));
     const w=dict.get(pointKey(P)).w,k=scale(w,-1n);k[i]+=BigInt(n);rel.push(k);orders.push(n);
     const old=entries.slice();let t=null;
     for(let j=1;j<n;j++){t=f.add(t,gens[i]);for(let e of old){let A=f.add(e.P,t),v=e.w.slice();v[i]+=BigInt(j);let s=pointKey(A);assert(!dict.has(s),"nonunique normal form");let rec={P:A,w:v};dict.set(s,rec);entries.push(rec)}}
   }
   assert(det(rel)===BigInt(entries.length),"normal form index");
   // Direct check of closure under every generator and representation.
   for(const e of entries){
     assert(pointKey(f.lin(gens,e.w))===pointKey(e.P),"normal form label");
     for(let P of gens)assert(dict.has(pointKey(f.add(e.P,P))),"subgroup not closed");
   }
   const Bnew=lll(rel.map(v=>linComb(B,v)));
   assert(det(Bnew)===det(B)*BigInt(entries.length),"refined index");
   for(let v of Bnew)assert(f.lin(D.native,v)===null,"refined kernel");
   const R={Bnew,dict,orders,size:entries.length,index:det(Bnew)};D.kernels.set(key,R);return R
 }
 const stages=[],initial=active.length,exemplars=[];
 for(let k=0;k<fresh.length;k++){
   const D=fresh[k],f=D.f,next=[];let wildcard=0,zeroTarget=0,multi=0,maxChildren=0;
   for(const A of active){
     const b=D.bLabs[A.i],c=D.cLabs[A.j],r=f.need(b,c);
     if(r<0){wildcard++;next.push(A);continue}
     const Qs=D.byRatio[r];if(!Qs.length){zeroTarget++;continue}
     const G=subgroup(A.B,D),P0=f.add(D.shift[A.j0],f.lin(D.native,A.z));let children=0;
     for(const Q of Qs){const dif=f.add(Q,neg(P0,f)),rep=G.dict.get(pointKey(dif));if(!rep)continue;
       let z=addv(A.z,linComb(A.B,rep.w));z=shorten({B:G.Bnew},z,A.j0);
       let P=f.add(D.shift[A.j0],f.lin(D.native,z));
       assert(pointKey(P)===pointKey(Q),"refined shift");
       let row=makePoint(gs[0],A.j0,z);
       // Recheck every forced condition and every new condition so far.
       const a0=F.map((_,t)=>ratioAt(0,row,t)),b0=lists[1][A.i].labels,c0=lists[2][A.j].labels;
       for(let t=0;t<F.length;t++)assert(F[t].ok(a0[t],b0[t],c0[t]),"lost forced condition");
       for(let t=0;t<=k;t++){let E=fresh[t],P=E.f.add(E.shift[A.j0],E.f.lin(E.native,z));assert(E.f.ok(E.f.ratio(P,E.ds[0]),E.bLabs[A.i],E.cLabs[A.j]),"lost refined condition")}
       next.push({...A,z,B:G.Bnew,lineage:[...A.lineage,[D.p,pointKey(Q)]]});children++;
     }
     if(children>1)multi++;maxChildren=Math.max(maxChildren,children);
   }
   const uniq=new Set(next.map(A=>A.i+","+A.j)),lineage=new Set(next.map(A=>A.lineage[0]));
   stages.push({p:D.p,full_curve_order:D.all,input_lattices:active.length,output_lattices:next.length,surviving_pairs:uniq.size,surviving_initial_cosets:lineage.size,wildcard,empty_ratio_fibers:zeroTarget,multi_branch_inputs:multi,max_children:maxChildren,kernel_types:D.kernels.size,kernel_image_sizes:[...new Set([...D.kernels.values()].map(x=>x.size))].sort((a,b)=>a-b)});
   active=next;
   if(!active.length)break;
   assert(active.length<200000,"branch limit; finite refinement unfinished");
 }
 const rows=active.map(A=>{
   const a=makePoint(gs[0],A.j0,A.z),b=lists[1][A.i],c=lists[2][A.j];
   return {i:A.i,j:A.j,j0:A.j0,mask:A.mask,lineage:A.lineage,z:A.z,B:A.B,index:det(A.B),a,b,c,old_mask_pass:oldPass([a,b,c])}
 });
 rows.sort((a,b)=>a.a.h<b.a.h?-1:a.a.h>b.a.h?1:0);
 // All surviving lattice descriptions are saved, not just a sample.
 return js({scope:"Exact affine refinement at the listed good primes for the complete Cartesian pair domain of the two 4096-element sampled axes. Rank-seven coefficients are unrestricted in the initial nine cosets, and all affine sublattices and ratio fibers are retained. No conclusion outside the two finite sampled axes or beyond the stated local conditions.",N,pairs:N*N,initial_compatible_cosets:initial,initial_incompatible_cosets:failed,preexcluded_cosets:preexcludedCosets,synthetic_controls:syntheticControls,prior_controls:priorControls,forced,extra,stages,remaining_lattices:rows.length,remaining_representatives_passing_old_masks:rows.filter(r=>r.old_mask_pass).length,remaining:rows,input_blobs:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,v.blob]))})
}
