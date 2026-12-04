function frontierCSP(files){
 const mod=(x,p)=>(x%p+p)%p, mb=(x,m)=>(x%m+m)%m,key=P=>P?P.join(","):"O",dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),assert=(v,s)=>{if(!v)throw Error(s)},R=n=>Array.from({length:n},(_,i)=>i),gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
 const ps=[71,251,107,193,79,11,17,29,47,59,61];
 const gs=[7,9,10].map(r=>{let b=JSON.parse(files[`base${r}.json`].text),l=JSON.parse(files[`local${r}.json`].text),U=files[`gram${r}.log`].text.split("\n")[0].slice(1,-1).split(";").map(v=>v.split(",").map(x=>BigInt(x.trim()))),mv=v=>U.map(a=>dot(a,v.map(BigInt)));return {r,D:BigInt(files[`base${r}.json`].text.match(/"D"\s*:\s*(\d+)/)[1]),G:b.ordinary,T:l.kernel.map(mv),S:(r===7?l.representatives:[l.coset]).map(mv)}});
 function field(p,g){let d=Number(g.D%BigInt(p)),iv=Array(p).fill(0);assert(d,"bad prime");iv[1]=1;for(let a=2;a<p;a++)iv[a]=mod(-Math.floor(p/a)*iv[p%a],p);
 const add=(P,Q)=>{if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q;if(x===u&&mod(y+v,p)===0)return null;let m=mod((x===u?3*x*x:v-y)*iv[mod(x===u?2*y:u-x,p)],p),a=mod(m*m-x-u,p);return [a,mod(m*(x-a)-y,p)]};
 const mul=(P,n)=>{if(n<0n)return mul(P&&[P[0],mod(-P[1],p)],-n);let Q=null;while(n){if(n&1n)Q=add(Q,P);P=add(P,P);n>>=1n}return Q};
 const G=g.G.map(P=>{let q=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!q[0][1]){assert(!q[1][1],"pole");return null}assert(q[1][1],"pole");return q.map(([a,b])=>mod(a*iv[b],p))});
 for(let P of G)if(P)assert(mod(P[1]**2-P[0]**3+432*d*d,p)===0,"curve");
 const lin=v=>v.reduce((P,n,i)=>add(P,mul(G[i],n)),null),ratio=P=>{if(!P)return p-1;let a=mod(36*d+P[1],p),b=mod(36*d-P[1],p);assert(a||b,"ratio");return b?mod(a*iv[b],p):p};
 function image(H){let L=[null],S=new Set(["O"]);for(let t=0;t<L.length;t++)for(let Q of H){let A=add(L[t],Q),s=key(A);if(!S.has(s)){S.add(s);L.push(A)}}return L}
 const H=g.T.map(lin),I=image(H),N=I.length;

 const span=P=>{let L=[null],Q=P;while(Q){L.push(Q);Q=add(Q,P)}return L};
 const L=I.map(span).sort((a,b)=>b.length-a.length)[0],n=L.length,m=N/n;let M=null;
 for(let Q of I){let A=span(Q);if(A.length!==m)continue;let S=new Set(L.flatMap(P=>A.map(Q=>key(add(P,Q)))));if(S.size===N){M=A;break}}
 assert(M,"decomposition");const labels=new Map(),points=[];for(let i=0;i<n;i++)for(let j=0;j<m;j++){let P=add(L[i],M[j]);labels.set(key(P),m===1?[i]:[i,j]);points.push(P)}
 assert(labels.size===N,"coordinates");
 for(let P of points)for(let Q of H){let a=labels.get(key(P)),b=labels.get(key(Q)),c=labels.get(key(add(P,Q)));assert(c&&c.every((x,i)=>x===(a[i]+b[i])%(i===0?n:m)),"group coordinates")}
 return {p,N,orders:m===1?[n]:[n,m],points,H,labels,lin,ratio,add,iv};
 }
 const Fs=gs.map(g=>ps.map(p=>field(p,g)));
 const zero=n=>Array(n).fill(0n), av=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]), prod=a=>a.reduce((s,v)=>s*BigInt(v),1n), js=x=>JSON.parse(JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v));
 function triangular(rows,d,tracks){
   let A=rows.map(v=>v.map(BigInt)),T=tracks?.map(v=>v.slice());
   function swap(i,j){[A[i],A[j]]=[A[j],A[i]];if(T)[T[i],T[j]]=[T[j],T[i]]}
   function sub(i,j,q){A[i]=av(A[i],A[j],-q);if(T)T[i]=av(T[i],T[j],-q)}
   function negate(i){A[i]=A[i].map(x=>-x);if(T)T[i]=T[i].map(x=>-x)}
   for(let k=0;k<d;k++){let i=A.findIndex((v,j)=>j>=k&&v[k]);assert(i>=k,"rank");swap(k,i);for(let j=k+1;j<A.length;j++)while(A[j][k]){sub(k,j,A[k][k]/A[j][k]);swap(k,j)}if(A[k][k]<0n)negate(k)}
   assert(A.slice(d).every(v=>v.every(x=>!x)),"residual");
   for(let k=0;k<d;k++)for(let j=0;j<k;j++)sub(j,k,(A[j][k]-mb(A[j][k],A[k][k]))/A[k][k]);
   return {B:A.slice(0,d),T:T?.slice(0,d),K:T?.slice(d)};
 }
 function reduce(v,B){v=v.map(BigInt);for(let k=0;k<B.length;k++)v=av(v,B[k],-(v[k]-mb(v[k],B[k][k]))/B[k][k]);return v}
 function axis(row,a){
   let m=row.flatMap(f=>f.orders),d=m.length,r=gs[a].r,g=R(r).map(j=>row.flatMap(f=>f.labels.get(key(f.H[j])))),Dg=m.map((v,i)=>m.map((_,j)=>i===j?v:0));
   let {B,T,K}=triangular([...g,...Dg],d,[...R(r).map(i=>R(r).map(j=>BigInt(i===j))),...Dg.map(()=>zero(r))]);
   let diag=B.map((v,i)=>Number(v[i])),D=Number(prod(diag)),image=prod(m)/BigInt(D);
   let encode=v=>v.reduce((s,x,i)=>s*diag[i]+Number(x),0),dec=i=>{let a=Array(d);for(let k=d-1;k>=0;k--){a[k]=BigInt(i%diag[k]);i=Math.floor(i/diag[k])}return a};
   let lab=v=>encode(reduce(v,B)),local=[],offset=0;
   for(let f of row){local.push(f.points.map(P=>{let v=zero(d);f.labels.get(key(P)).forEach((x,i)=>v[offset+i]=BigInt(x));return lab(v)}));offset+=f.orders.length}

   // Sparse reductions: only decode states that are actually touched.
   const bn=B.map(v=>v.map(Number));
   const decodeN=i=>{let v=Array(d);for(let k=d-1;k>=0;k--){v[k]=i%diag[k];i=Math.floor(i/diag[k])}return v};
   function reduceN(v,b,ds){v=v.slice();for(let k=0;k<d;k++){let q=Math.floor(v[k]/ds[k]);if(q)for(let j=k;j<d;j++){v[j]-=q*b[k][j];assert(Number.isSafeInteger(v[j]),"integer reduction")}}return v.reduce((s,x,i)=>s*ds[i]+x,0)}
   const add=(i,j)=>{let a=decodeN(i),b=decodeN(j);return reduceN(a.map((v,k)=>v+b[k]),bn,diag)};
   const starts=[];let off=0;for(let f of row){starts.push(off);off+=f.orders.length}
   function subgroup(mask){let extra=[];for(let p=0;p<row.length;p++)if(mask&(1<<p))for(let j=0;j<row[p].orders.length;j++){let v=zero(d);v[starts[p]+j]=1n;extra.push(v)}
     let H=triangular([...B,...extra],d).B,ds=H.map((v,i)=>Number(v[i])),bn2=H.map(v=>v.map(Number)),det=Number(prod(ds));assert(D%det===0,"subgroup index");
     const project=(i,sign=1)=>reduceN(decodeN(i).map(v=>sign*v),bn2,ds);
     return {det,project};
   }
   const neg=i=>reduceN(decodeN(i).map(v=>-v),bn,diag),chars=[]; // HNF gives exact quotient; kernel determinant and membership checked below.
   let kb=triangular(K,r).B,detK=kb.reduce((s,v,i)=>s*v[i],1n);assert(detK===image,"kernel determinant");
   const nativeLabels=n=>m.map((M,i)=>Number(mb(n.reduce((s,x,j)=>s+x*BigInt(g[j][i]),0n),BigInt(M))));
   assert(kb.every(v=>nativeLabels(v).every(x=>x===0)),"kernel rows");
   const lift=(targets,coset)=>{
     let v=targets.flatMap((j,pi)=>row[pi].labels.get(key(row[pi].points[j]))).map(BigInt),old=v.slice(),n=zero(r);
     for(let k=0;k<d;k++){assert(v[k]%B[k][k]===0n,"nonmember");let q=v[k]/B[k][k];v=av(v,B[k],-q);n=av(n,T[k],q)}
     assert(v.every(x=>!x),"lift remainder");
     for(let k=0;k<r;k++){let h=kb[k][k],q=(n[k]-mb(n[k]+h/2n,h)+h/2n)/h;n=av(n,kb[k],-q)}
     assert(nativeLabels(n).every((x,i)=>BigInt(x)===old[i]),"native coefficient lift");
     let s=gs[a].S[a===0?coset:0],ordinary=n.reduce((v,x,i)=>av(v,gs[a].T[i],x),s.slice());
     assert(row.every((f,i)=>key(f.lin(ordinary))===key(f.add(f.lin(s),f.points[targets[i]]))),"elliptic point lift");
     return {native:n,ordinary}
   };
   return {m,g,B,diag,D,image,local,add,neg,chars,kb,lift,subgroup};
 }
 const ok=(a,b,c,p)=>{let q=[a,b,c].map(x=>x===p?[1,0]:[x,1]);return mod(q[0][0]*q[1][0]*q[2][0]-q[0][1]*q[1][1]*q[2][1],p)===0};

 function joined(k){
   const ax=Fs.map((row,a)=>axis(row.slice(0,k),a)),[A,B,C]=ax.map(x=>x.D),size=A*B*C,enc=(a,b,c)=>(a*B+b)*C+c,dec=i=>[Math.floor(i/(B*C)),Math.floor(i/C)%B,i%C],full=(1<<k)-1;
   assert(Number.isSafeInteger(size),"quotient size");
   // H_S=(L+Z^S)/L. Its index is det(L+Z^S); use the product formula
   // for intersection with the complementary subgroup. No dense group tables.
   const dets=ax.map(x=>R(full+1).map(mask=>x.subgroup(mask).det));
   const frontier=R(full+1).map(mask=>prod(dets.map((v,a)=>{let q=ax[a].D/(v[mask]*v[full^mask]);assert(Number.isInteger(q),"intersection size");return q})));
   // Minimize maximum frontier, then total frontier, over all prime orders.
   const best=Array(full+1);best[0]={max:1n,sum:1n,order:[]};
   for(let mask=1;mask<=full;mask++)for(let p=0;p<k;p++)if(mask&(1<<p)){let b=best[mask^(1<<p)],v={max:b.max>frontier[mask]?b.max:frontier[mask],sum:b.sum+frontier[mask],order:[...b.order,p]};if(!best[mask]||v.max<best[mask].max||v.max===best[mask].max&&v.sum<best[mask].sum)best[mask]=v}
   const order=best[full].order,den=prod(ax.map(x=>x.image)),results=[];
   for(let j=0;j<gs[0].S.length;j++){
     const weights=[];
     for(let pi=0;pi<k;pi++){
       let p=ps[pi],O=Fs.map((row,a)=>{let f=row[pi],s=f.lin(gs[a].S[a===0?j:0]);return f.points.map((Q,i)=>({r:f.ratio(f.add(s,Q)),l:ax[a].local[pi][i],i}))}),W=new Map(),third=new Map();
       for(let c of O[2]){if(!third.has(c.r))third.set(c.r,[]);third.get(c.r).push(c)}
       const inc=(a,b,c)=>{let l=enc(a.l,b.l,c.l);if(!W.has(l))W.set(l,[]);W.get(l).push([a.i,b.i,c.i])};
       for(let a of O[0])for(let b of O[1]){if((a.r===0&&b.r===p)||(a.r===p&&b.r===0)){for(let c of O[2])inc(a,b,c);continue}let req=a.r===0||b.r===0?p:a.r===p||b.r===p?0:Fs[0][pi].iv[a.r*b.r%p];for(let c of third.get(req)||[])inc(a,b,c)}
       let V=new Map();for(let a of O[0])for(let b of O[1])for(let c of O[2])if(ok(a.r,b.r,c.r,p)){let l=enc(a.l,b.l,c.l);V.set(l,(V.get(l)||0)+1)}
       assert(V.size===W.size&&[...W].every(([l,t])=>V.get(l)===t.length),"direct ratio histogram");weights.push(W)
     }
     function run(ord,keep=false){
       let X=new Map([[0,1n]]),mask=0,trace=[1],transitions=0,history=keep?[X]:null;
       for(let p of ord){
         mask|=1<<p;let Y=new Map(),Q=ax.map(x=>x.subgroup(full^mask)),buckets=new Map();
         const pk=v=>v.join(",");
         for(let [l,L] of weights[p]){let w=dec(l),k=pk(w.map((v,a)=>Q[a].project(v)));if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push([w,BigInt(L.length)])}
         const proj=ax.map(()=>new Map()),sum=ax.map(()=>new Map());
         function need(a,v){if(!proj[a].has(v))proj[a].set(v,Q[a].project(v,-1));return proj[a].get(v)}
         function plus(a,u,v){let cache=sum[a],k=u*ax[a].D+v;if(!cache.has(k))cache.set(k,ax[a].add(u,v));return cache.get(k)}
         for(let [x,v] of X){let u=dec(x),W=buckets.get(pk(u.map((v,a)=>need(a,v))))||[];for(let [w,n] of W){transitions++;let z=enc(...u.map((v,a)=>plus(a,v,w[a])));Y.set(z,(Y.get(z)||0n)+v*n)}}
         X=Y;assert(BigInt(X.size)<=frontier[mask],"frontier bound");trace.push(X.size);if(keep)history.push(X)
       }
       assert(X.size<=1&&(!X.size||X.has(0)),"terminal support");return {count:X.get(0)||0n,trace,transitions,history}
     }
     const forward=run(order,true),backward=run(order.slice().reverse());assert(forward.count===backward.count,"reverse pruned count");
     // Trace actual compatible local point triples back to integral group coefficients.
     const extra=[67,89,97,101,113,127,137,149,151,157,163,167,173,179,181,191].filter(p=>gs.every(g=>g.D%BigInt(p)!==0n));
     const fresh=extra.map(p=>gs.map(g=>field(p,g)));
     let seed=(0x6a09e667+j)>>>0;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
     const samples=[],seen=new Set();
     for(let trial=0;trial<64;trial++){
       let x=0,targets=Array.from({length:3},()=>Array(k));
       for(let step=k-1;step>=0;step--){
         let pi=order[step],u=dec(x),choices=[];
         for(let [l,L] of weights[pi]){let w=dec(l),v=enc(...u.map((z,a)=>ax[a].add(z,ax[a].neg(w[a]))));if(forward.history[step].has(v))choices.push([v,L])}
         assert(choices.length,"backtrack support");let [v,L]=choices[rand(choices.length)],t=L[rand(L.length)];for(let a=0;a<3;a++)targets[a][pi]=t[a];x=v;
       }
       assert(x===0,"backtrace root");let coeffs=ax.map((a,i)=>a.lift(targets[i],j));
       let sig=coeffs.map(c=>c.ordinary.join(",")).join(";");if(seen.has(sig))continue;seen.add(sig);
       assert(R(k).every(pi=>ok(...Fs.map((row,a)=>row[pi].ratio(row[pi].lin(coeffs[a].ordinary))),ps[pi])),"actual eleven prime cycle");
       let passes=extra.filter((p,i)=>ok(...fresh[i].map((f,a)=>f.ratio(f.lin(coeffs[a].ordinary))),p));
       samples.push({targets,coeffs,passes});
     }
     delete forward.history;delete backward.history;
     results.push({coset:j,extra,samples,per_prime:weights.map(W=>({labels:W.size,point_triples:[...W.values()].reduce((s,v)=>s+v.length,0)})),joint_passing:forward.count,joint_possible:den,forward,backward})
   }
   return {primes:ps.slice(0,k),quotient_size:size,axes:ax.map(x=>({orders:x.m,generators:x.g,hermite:x.B,quotient_order:x.D,full_joint_image:x.image,dual_characters:x.chars,native_kernel:x.kb})),joint_possible:den,order:order.map(i=>ps[i]),max_frontier:best[full].max,sum_frontier:best[full].sum,frontier_by_subset:frontier,results}
 }
 const eleven=joined(11);
 return js({scope:"Exact eleven-prime joint group counts, fixed rank-26 surface; HNF quotient and kernel determinant certify the lattice, forward and reverse exact elimination and independent local ratio histograms. No global solution claimed.",inputs:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,v.blob])),eleven});
}
