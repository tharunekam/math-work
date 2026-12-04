function joint25(files,J,L,D){
 const A=(x,m)=>{if(!x)throw Error(m)},mod=(x,p)=>(x%p+p)%p,mb=(x,p)=>(x%p+p)%p,R=n=>Array.from({length:n},(_,i)=>i),zero=n=>R(n).map(()=>0n),key=P=>P?P.join(","):"O",add=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),lin=(v,B)=>v.reduce((s,x,i)=>add(s,B[i],x),zero(B[0].length)),mat=s=>s.slice(1,-1).split(";").map(v=>v.split(",").map(x=>BigInt(x.trim()))),abs=x=>x<0n?-x:x;
 const axes=[7,9,10].map((n,a)=>{let lines=files[`gram${n}.log`].split("\n"),U=mat(lines[0]),M=mat(lines[1]),l=JSON.parse(files[`local${n}.json`]),T=l.kernel.map(v=>U.map(row=>dot(row,v.map(BigInt))));return {n,M,d:BigInt(files[`base${n}.json`].match(/"D"\s*:\s*(\d+)/)[1]),G:JSON.parse(files[`base${n}.json`]).ordinary,K:L.kernel[a].map(v=>v.map(BigInt))}});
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
 const ps=[163,179,359],F=axes.map(g=>ps.map(p=>field(g,p)));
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
  return {local,G,index,independentProduct:product,full};
 });
 function reduce(B,g){let C=B.map(v=>v.slice()),n=C.length,M=g.M.map(v=>v.map(x=>Number(x)/1e7)),ip=(a,b)=>a.reduce((s,x,i)=>s+x*M[i].reduce((t,y,j)=>t+y*b[j],0),0),score=v=>dot(v,g.M.map(row=>dot(row,v)));let mu,star,norm;
  function gs(){mu=[];star=[];norm=[];for(let i=0;i<n;i++){let v=C[i].map(Number),w=v.slice(),a=[];for(let j=0;j<i;j++){let q=ip(v,star[j])/norm[j];a.push(q);w=w.map((x,k)=>x-q*star[j][k])}mu.push(a);star.push(w);norm.push(ip(w,w));A(Number.isFinite(norm[i])&&norm[i]>0,"Gram")}}
  try{gs();let k=1,t=0;while(k<n){A(++t<20000,"LLL limit");for(let j=k-1;j>=0;j--){let q=Math.round(mu[k][j]);A(Number.isSafeInteger(q),"round");if(q){C[k]=add(C[k],C[j],-BigInt(q));gs()}}if(norm[k]>=(.75-mu[k][k-1]**2)*norm[k-1])k++;else{[C[k],C[k-1]]=[C[k-1],C[k]];gs();k=Math.max(1,k-1)}}A(abs(det(C))===abs(det(B)),"LLL determinant");return {C,score,center(v){let w=v.slice();for(let i=n-1;i>=0;i--){let q=Math.round(ip(w.map(Number),star[i])/norm[i]);if(!Number.isSafeInteger(q))return v;w=add(w,C[i],-BigInt(q))}return score(w)<score(v)?w:v}}}catch(e){return {C:B,score,center:v=>v,fallback:String(e)}}
 }

 const old=D.fixed,all=[...old,...ps],extra=D.extras.filter(p=>!ps.includes(p));
 const OF=old.map(p=>axes.map(g=>field(g,p))), EF=extra.map(p=>axes.map(g=>field(g,p)));
 A(axes.every((g,a)=>OF.every(ff=>g.K.every(v=>!ff[a].ev(v)))),"17-prime kernel");
 let red=Q.map((q,a)=>reduce(q.full,axes[a]));
 A(red.every((r,a)=>abs(det(r.C))===abs(det(Q[a].full))),"reduced basis index");
 const good=(a,b,c,p)=>mod(a[0]*b[0]*c[0]-a[1]*b[1]*c[1],p)===0;
 const passes=(V,ff,p)=>{let z=ff.map((f,a)=>f.ratio(f.ev(V[a])));return good(...z,p)};
 let result=[],best=[],totalLifts=0,seed=917325;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const totalScore=r=>r.score.reduce((s,v)=>s+v,0n);
 const compare=(a,b)=>b.extra.length-a.extra.length||(totalScore(a)<totalScore(b)?-1:totalScore(a)>totalScore(b)?1:0);
 for(let s of D.rows.filter(x=>!x.dead.length)){
  let V=s.coefficients.map(v=>v.map(BigInt));
  let hist=ps.map((p,i)=>{
   let O=Q.map((q,a)=>{let f=F[a][i],base=f.ev(V[a]);return q.local[i].H.map(x=>({x,l:q.local[i].labels.get(x),r:f.ratio(f.plus(base,x))}))}),M=new Map();
   let inv=R(p).map(x=>{if(!x)return 0;for(let y=1;y<p;y++)if(x*y%p===1)return y;throw Error("inv")}),rkey=(n,d)=>d?mod(n*inv[d],p):p;
   let bins=new Map();for(let c of O[2]){let k=rkey(...c.r);if(!bins.has(k))bins.set(k,[]);bins.get(k).push(c)}
   for(let a of O[0])for(let b of O[1]){let n=a.r[0]*b.r[0]%p,d=a.r[1]*b.r[1]%p;let cs=n===0&&d===0?O[2]:(bins.get(rkey(d,n))||[]);for(let c of cs){A(good(a.r,b.r,c.r,p),"ratio join");let k=[a.l,b.l,c.l].join(","),z=M.get(k);if(!z){z={n:0,points:[]};M.set(k,z)}z.n++;z.points.push([a.x,b.x,c.x])}}
   return M;
  });
  let count=0n,patterns=[];
  for(let a of Q[0].G)for(let b of Q[1].G)for(let c of Q[2].G){let z=[a,b,c],h=ps.map((p,i)=>hist[i].get(z.map(t=>t.labels[i]).join(",")));if(h.every(Boolean)){let n=h.reduce((s,t)=>s*BigInt(t.n),1n);count+=n;patterns.push({z,h,n})}}
  result.push({id:s.id,coset:s.coset,exact_joint_points:count,patterns:patterns.length,local_histogram_sizes:hist.map(x=>x.size)});
  if(!patterns.length)continue;
  let candidates=[],seen=new Set();
  for(let sample=0;sample<96&&candidates.length<32;sample++){
   let choice=patterns[sample===0?0:rand(patterns.length)],points=choice.h.map(h=>h.points[sample===0?0:rand(h.points.length)]),k=points.flat().join(",");if(seen.has(k))continue;seen.add(k);
   let W=V.map((v,a)=>{
    let q=Q[a],z=choice.z[a],w=add(v,z.v);
    for(let i=0;i<ps.length;i++){
     let f=F[a][i],base=f.ev(z.v),target=points[i][a],neg=0;if(base){let [x,y]=f.C[base];neg=f.C.findIndex(t=>t&&t[0]===x&&t[1]===mod(-y,ps[i]));A(neg>0,"negation")}
     let delta=f.plus(target,neg);A(q.local[i].lifts.has(delta),"independent lift");w=add(w,q.local[i].lifts.get(delta))
    }return red[a].center(w)
   });
   A(OF.every(ff=>ff.every((f,a)=>f.ev(W[a])===f.ev(V[a]))),"old fidelity");
   A(ps.every((p,i)=>F.every((ff,a)=>ff[i].ev(W[a])===ff[i].plus(ff[i].ev(V[a]),points[i][a]))),"new fidelity");
   A(ps.every((p,i)=>passes(W,F.map(ff=>ff[i]),p)),"new condition");
   let score=W.map((v,a)=>red[a].score(v)),extras=extra.filter((p,i)=>passes(W,EF[i],p));
   candidates.push({id:s.id,coset:s.coset,coefficients:W,score,extra:extras,points,labels:choice.z.map(z=>z.labels)});
  }
  totalLifts+=candidates.length;candidates.sort(compare);let min=candidates.reduce((a,b)=>totalScore(a)<totalScore(b)?a:b);
  best.push({id:s.id,coset:s.coset,sampled:candidates.length,bestExtra:candidates[0],minimumHeight:min,allCandidates:candidates});
 }
 let out={scope:"Exact complete 163/179/359 joint image for 82 selected 17-prime subclasses. No root solution. Sampled actual lifts are heuristic; exact counts and zero cases unconditional within marked subclasses.",old,primes:ps,extras:extra,axes:Q.map(q=>({imageOrder:q.index,independentProduct:q.independentProduct,sharedOrder:q.G.length,localImageSizes:q.local.map(t=>t.H.length),independentSizes:q.local.map(t=>t.I.length),sharedSizes:q.local.map(t=>t.cosets.length)})),ambient:Q.reduce((s,q)=>s*q.index,1n),sharedTriples:Q.reduce((s,q)=>s*q.G.length,1),kernel:Q.map(q=>q.full),reducedKernel:red.map(r=>r.C),reductionFallback:red.map(r=>r.fallback??null),results:result,best,totalLifts};
 return JSON.parse(JSON.stringify(out,(_,v)=>typeof v==="bigint"?String(v):v))
}
