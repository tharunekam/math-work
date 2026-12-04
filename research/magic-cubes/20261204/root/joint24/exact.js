function exact24(files,J,P,L){
 const A=(x,m)=>{if(!x)throw Error(m)},mod=(x,p)=>(x%p+p)%p,mb=(x,p)=>(x%p+p)%p,R=n=>Array.from({length:n},(_,i)=>i),zero=n=>R(n).map(()=>0n),key=P=>P?P.join(","):"O",add=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),lin=(v,B)=>v.reduce((s,x,i)=>add(s,B[i],x),zero(B[0].length)),mat=s=>s.slice(1,-1).split(";").map(v=>v.split(",").map(x=>BigInt(x.trim()))),abs=x=>x<0n?-x:x;
 const axes=[7,9,10].map((n,a)=>{let lines=files[`gram${n}.log`].split("\n"),U=mat(lines[0]),M=mat(lines[1]),l=JSON.parse(files[`local${n}.json`]),T=l.kernel.map(v=>U.map(row=>dot(row,v.map(BigInt))));return {n,M,d:BigInt(files[`base${n}.json`].match(/"D"\s*:\s*(\d+)/)[1]),G:JSON.parse(files[`base${n}.json`]).ordinary,K:J.eleven.axes[a].native_kernel.map(v=>lin(v.map(BigInt),T))}});
 function det(B){let m=B.map(v=>v.slice()),n=m.length,prev=1n,sgn=1n;for(let k=0;k<n-1;k++){let i=m.findIndex((v,i)=>i>=k&&v[k]);if(i<0)return 0n;if(i!==k){[m[i],m[k]]=[m[k],m[i]];sgn=-sgn}let t=m[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let z=m[i][j]*t-m[i][k]*m[k][j];A(z%prev===0n,"Bareiss");m[i][j]=z/prev}for(let i=k+1;i<n;i++)m[i][k]=0n;prev=t}return sgn*m[n-1][n-1]}
 function hnf(B){let C=B.map(v=>v.slice()),n=C.length;for(let i=0;i<n;i++){let k=C.findIndex((v,j)=>j>=i&&v[i]);A(k>=i,"rank");[C[i],C[k]]=[C[k],C[i]];for(let j=i+1;j<n;j++)while(C[j][i]){let q=C[i][i]/C[j][i];C[i]=add(C[i],C[j],-q);[C[i],C[j]]=[C[j],C[i]]}if(C[i][i]<0n)C[i]=C[i].map(x=>-x);for(let j=0;j<i;j++)C[j]=add(C[j],C[i],-(C[j][i]-mb(C[j][i],C[i][i]))/C[i][i])}A(abs(det(C))===abs(det(B)),"HNF determinant");return C}
 function field(g,p){
  let d=Number(g.d%BigInt(p));A(d&&p>3,"good prime");let pow=(a,k)=>{let b=1;while(k){if(k&1)b=b*a%p;a=a*a%p;k>>=1}return b},inv=x=>{A(x,"inverse");return pow(x,p-2)};
  let sq=R(p).map(()=>[]);for(let y=0;y<p;y++)sq[y*y%p].push(y);let C=[null];for(let x=0;x<p;x++)for(let y of sq[mod(x*x*x-432*d*d,p)])C.push([x,y]);let ids=new Map(C.map((v,i)=>[key(v),i])),N=C.length;
  function plus(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=C[P],[z,w]=C[Q];if(x===z&&mod(y+w,p)===0)return 0;let m=mod((x===z?3*x*x:w-y)*inv(mod(x===z?2*y:z-x,p)),p),u=mod(m*m-x-z,p),v=mod(m*(x-u)-y,p),i=ids.get(key([u,v]));A(i!==undefined,"curve");return i}
  function mul(P,n){n=Number(mb(BigInt(n),BigInt(N)));let Q=0;while(n){if(n&1)Q=plus(Q,P);P=plus(P,P);n>>=1}return Q}
  let G=g.G.map(P=>{let z=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!z[0][1]){A(!z[1][1],"pole");return 0}let i=ids.get(key(z.map(([a,b])=>mod(a*inv(b),p))));A(i!==undefined,"point");return i});
  let ev=v=>v.reduce((q,n,i)=>plus(q,mul(G[i],n)),0),ratio=P=>P?[mod(36*d+C[P][1],p),mod(36*d-C[P][1],p)]:[p-1,1];return {p,N,C,plus,ev,ratio};
 }
 const ps=P.primes,F=axes.map(g=>ps.map(p=>field(g,p)));
 function subgroup(f,G){let L=[0],s=new Set(L);for(let i=0;i<L.length;i++)for(let q of G){let z=f.plus(L[i],q);if(!s.has(z)){s.add(z);L.push(z)}}return L}
 function restrict(B,f){
  let n=B.length,H=B.map(f.ev),L=new Map([[0,zero(n)]]),rels=[];
  for(let j=0;j<n;j++){let q=H[j],v=q,k=1;while(!L.has(v)){v=f.plus(v,q);A(++k<=f.N,"relative order")}
   let e=zero(n);e[j]=BigInt(k);rels.push(add(e,L.get(v),-1n));let entries=[...L.entries()];v=0;
   for(let t=1;t<k;t++){v=f.plus(v,q);for(let [z,w] of entries){let u=f.plus(z,v);A(!L.has(u),"coset collision");let c=w.slice();c[j]+=BigInt(t);L.set(u,c)}}}
  let C=hnf(rels.map(v=>lin(v,B)));A(abs(det(C))===abs(det(B))*BigInt(L.size),"kernel index");A(C.every(v=>!f.ev(v)),"kernel zero");for(let [q,w] of L)A(f.ev(lin(w,B))===q,"representative");
  return {C,L};
 }
 // I_i is the image of the kernel of every other prime. These factors are
 // independently movable, so the shared quotient removes ALL higher-order
 // dependencies, not just pairwise ones.
 let Q=axes.map((g,a)=>{
  let B=hnf(g.K),full=B;for(let f of F[a])full=restrict(full,f).C;
  A(JSON.stringify(full.map(v=>v.map(String)))===JSON.stringify(L.kernel[a]),"same full kernel");
  let local=F[a].map((f,i)=>{
   let C=B;for(let j=0;j<ps.length;j++)if(j!==i)C=restrict(C,F[a][j]).C;
   let H=subgroup(f,B.map(f.ev)),I=subgroup(f,C.map(f.ev)),labels=new Map(),cosets=[],lifts=new Map(),rr=restrict(C,f);
   A(I.length===rr.L.size,"independent subgroup count");A(abs(det(C))*BigInt(I.length)===abs(det(full)),"independent index");
   for(let [z,v] of rr.L)lifts.set(z,lin(v,C));
   for(let x of H){if(labels.has(x))continue;let id=cosets.length,Y=I.map(y=>f.plus(x,y));for(let z of Y){A(!labels.has(z),"coset overlap");labels.set(z,id)}cosets.push(Y)}
   A(labels.size===H.length,"quotient partition");return {H,I,labels,cosets,lifts,C};
  });
  let gen=B.map(v=>F[a].map((f,i)=>local[i].labels.get(f.ev(v)))),reps=local.map(x=>x.cosets.map(c=>c[0])),table=local.map((q,i)=>reps[i].map(x=>reps[i].map(y=>q.labels.get(F[a][i].plus(x,y))))),G=[{labels:zero(ps.length).map(Number),v:zero(g.n)}],seen=new Set([G[0].labels.join(",")]);
  for(let k=0;k<G.length;k++)for(let j=0;j<gen.length;j++){let z=G[k].labels.map((x,i)=>table[i][x][gen[j][i]]),s=z.join(",");if(!seen.has(s)){seen.add(s);G.push({labels:z,v:add(G[k].v,B[j])})}}
  let index=abs(det(full))/abs(det(B)),product=local.reduce((s,q)=>s*BigInt(q.I.length),1n);
  A(BigInt(G.length)*product===index,"shared quotient exact image order");
  for(let z of G)A(F[a].every((f,i)=>local[i].labels.get(f.ev(z.v))===z.labels[i]),"global representative");
  return {local,G,index,independentProduct:product};
 });
 let combo=Q.reduce((s,q)=>s*q.G.length,1),results=[],lifts=[];
 A(combo<10000000,"manageable quotient");
 const good=(a,b,c,p)=>mod(a[0]*b[0]*c[0]-a[1]*b[1]*c[1],p)===0;
 for(let [id,s] of P.results.entries()){
  let V=s.coefficients.map(v=>v.map(BigInt));
  // Per prime, enumerate actual compatible point triples, grouped by the
  // exact shared quotient coordinates. Retain a representative for lifting.
  let hist=ps.map((p,i)=>{
   let O=Q.map((q,a)=>{let f=F[a][i],base=f.ev(V[a]);return q.local[i].H.map(x=>({x,l:q.local[i].labels.get(x),r:f.ratio(f.plus(base,x))}))}),M=new Map();
   for(let a of O[0])for(let b of O[1])for(let c of O[2])if(good(a.r,b.r,c.r,p)){let k=[a.l,b.l,c.l].join(","),z=M.get(k);if(!z){z={n:0,point:[a.x,b.x,c.x]};M.set(k,z)}z.n++}return M;
  });
  let count=0n,patterns=0,choice=null;
  for(let a of Q[0].G)for(let b of Q[1].G)for(let c of Q[2].G){let z=[a,b,c],h=ps.map((p,i)=>hist[i].get(z.map(t=>t.labels[i]).join(",")));if(h.every(Boolean)){count+=h.reduce((s,t)=>s*BigInt(t.n),1n);patterns++;if(!choice)choice={z,h}}}
  A(!count||s.pairwiseWitness,"exact implies pairwise");
  results.push({id,coset:s.coset,compatible_patterns:patterns,exact_joint_points:count,local_histogram_sizes:hist.map(x=>x.size)});
  if(!choice)continue;
  let W=V.map((v,a)=>{
   let q=Q[a],z=choice.z[a],w=add(v,z.v);
   for(let i=0;i<ps.length;i++){
    let f=F[a][i],base=f.ev(z.v),target=choice.h[i].point[a],neg=0;
    if(base){let [x,y]=f.C[base];neg=f.C.findIndex(t=>t&&t[0]===x&&t[1]===mod(-y,ps[i]));A(neg>0,"negation")}
    let delta=f.plus(target,neg);A(q.local[i].lifts.has(delta),"independent lift");w=add(w,q.local[i].lifts.get(delta));
   }
   return w;
  });
  A(ps.every((p,i)=>F.every((ff,a)=>ff[i].ev(W[a])===ff[i].plus(ff[i].ev(V[a]),choice.h[i].point[a]))),"actual simultaneous lift");
  // Reduce using the saved unimodular Gram-reduced basis and nearest-plane.
  let U=W.map((v,a)=>{let B=L.reduced_kernel[a].map(w=>w.map(BigInt)),M=axes[a].M.map(w=>w.map(x=>Number(x)/1e7)),ip=(a,b)=>a.reduce((s,x,i)=>s+x*M[i].reduce((t,y,j)=>t+y*b[j],0),0),star=[],norm=[];for(let b of B){let w=b.map(Number);for(let j=0;j<star.length;j++){let c=ip(w,star[j])/norm[j];w=w.map((x,k)=>x-c*star[j][k])}star.push(w);norm.push(ip(w,w))}let w=v;for(let j=B.length-1;j>=0;j--){let n=Math.round(ip(w.map(Number),star[j])/norm[j]);if(!Number.isSafeInteger(n))return v;w=add(w,B[j],-BigInt(n))}return w});
  A(ps.every((p,i)=>F.every((ff,a)=>ff[i].ev(U[a])===ff[i].ev(W[a]))),"centering fidelity");
  let score=U.map((v,a)=>dot(v,axes[a].M.map(row=>dot(row,v))));
  lifts.push({id,coset:s.coset,coefficients:U,score,selectedSharedLabels:choice.z.map(z=>z.labels),selectedPointShifts:choice.h.map(h=>h.point)});
 }
 let ambient=Q.reduce((s,q)=>s*q.index,1n);
 return JSON.parse(JSON.stringify({scope:"Exact complete joint six-prime image and compatible counts, restricted to 175 marked eleven-prime classes. Independent-factor quotient accounts for every higher-order dependency. Not a rational row.",primes:ps,axes:Q.map(q=>({imageOrder:q.index,independentProduct:q.independentProduct,sharedOrder:q.G.length,localImageSizes:q.local.map(t=>t.H.length),independentSizes:q.local.map(t=>t.I.length),sharedSizes:q.local.map(t=>t.cosets.length)})),ambient,sharedTriples:combo,screened:results.length,excluded:results.filter(x=>!x.compatible_patterns).length,lifted:lifts.length,results,lifts},(_,v)=>typeof v==="bigint"?String(v):v));
}
