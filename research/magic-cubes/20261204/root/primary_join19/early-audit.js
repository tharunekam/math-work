function auditBeam(files,meta,steps){
 const M=(a,p)=>(a%p+p)%p, mb=(a,p)=>(a%p+p)%p, R=n=>Array.from({length:n},(_,i)=>i), zero=n=>R(n).map(()=>0n), unit=(n,i)=>R(n).map(j=>i===j?1n:0n), sum=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]), dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),mv=(A,v)=>A.map(row=>dot(row,v)),key=P=>P?P.join(","):"O",assert=(x,s)=>{if(!x)throw Error(s)},read=n=>JSON.parse(files[n].text);
 const gs=[7,9,10].map(r=>{let b=read(`base${r}.json`),l=read(`local${r}.json`),U=files[`gram${r}.log`].text.split("\n")[0].slice(1,-1).split(";").map(row=>row.split(",").map(x=>BigInt(x.trim()))),T=l.kernel.map(v=>mv(U,v.map(BigInt))),S=(r===7?l.representatives:[l.coset]).map(v=>mv(U,v.map(BigInt)));return {r,D:BigInt(files[`base${r}.json`].text.match(/"D"\s*:\s*(\d+)/)[1]),G:b.ordinary,T,S}});
 function field(p,g){
  let d=Number(g.D%BigInt(p));assert(d,"bad prime");const inv=x=>{let t=1,b=M(x,p),n=p-2;assert(b,"zero denominator");while(n){if(n&1)t=t*b%p;b=b*b%p;n>>=1}return t};
  function add(A,B){if(!A)return B;if(!B)return A;let [x,y]=A,[u,v]=B;if(x===u&&M(y+v,p)===0)return null;let slope=x===u?M(3*x*x*inv(2*y),p):M((v-y)*inv(u-x),p),z=M(slope*slope-x-u,p);return [z,M(slope*(x-z)-y,p)]}
  const neg=P=>P&&[P[0],M(-P[1],p)];
  function mul(P,n){if(n<0n)return mul(neg(P),-n);let A=null;for(;n;n>>=1n){if(n&1n)A=add(A,P);P=add(P,P)}return A}
  const G=g.G.map(P=>{let q=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!q[0][1]){assert(!q[1][1],"pole");return null}assert(q[1][1],"pole");return q.map(([a,b])=>M(a*inv(b),p))});
  for(let P of G)if(P)assert(M(P[1]*P[1]-P[0]*P[0]*P[0]+432*d*d,p)===0,"curve");
  const lin=v=>v.reduce((A,n,i)=>add(A,mul(G[i],n)),null),ratio=P=>{if(!P)return p-1;let a=M(36*d+P[1],p),b=M(36*d-P[1],p);assert(a||b,"ratio");return b?M(a*inv(b),p):p};
  return {p,add,neg,mul,lin,ratio}
 }
 // Exact row Hermite reduction of an arbitrary list of integer generators.
 // Every operation is unimodular on the row list; discarded rows must vanish.
 function hnf(A,n){A=A.filter(v=>v.some(Boolean)).map(v=>v.slice());for(let k=0;k<n;k++){let i=A.findIndex((v,j)=>j>=k&&v[k]!==0n);assert(i>=k,"rank");[A[k],A[i]]=[A[i],A[k]];for(let j=k+1;j<A.length;j++)while(A[j][k]){let q=A[k][k]/A[j][k];A[k]=sum(A[k],A[j],-q);[A[k],A[j]]=[A[j],A[k]]}if(A[k][k]<0n)A[k]=A[k].map(x=>-x);for(let j=0;j<k;j++){let q=(A[j][k]-mb(A[j][k],A[k][k]))/A[k][k];A[j]=sum(A[j],A[k],-q)}}assert(A.slice(n).every(v=>v.every(x=>x===0n)),"nonzero residual");return A.slice(0,n)}
 const index=B=>hnf(B,B.length).reduce((s,v,i)=>s*v[i],1n);
 function quotient(B,F){let n=B.length,P=B.map(F.lin),nodes=[{P:null,v:zero(n)}],dict=new Map([["O",nodes[0]]]),rel=[];for(let t=0;t<nodes.length;t++){let a=nodes[t];for(let i=0;i<n;i++){let Q=F.add(a.P,P[i]),w=sum(a.v,unit(n,i)),b=dict.get(key(Q));if(!b){b={P:Q,v:w};dict.set(key(Q),b);nodes.push(b)}else rel.push(sum(w,b.v,-1n))}assert(nodes.length<2*F.p+10,"image size");}
  let K0=hnf(rel,n);assert(K0.reduce((s,v,i)=>s*v[i],1n)===BigInt(nodes.length),"Schreier index");let K=hnf(K0.map(w=>w.reduce((v,c,i)=>sum(v,B[i],c),zero(n))),n);assert(index(K)===index(B)*BigInt(nodes.length),"kernel index");for(let v of K)assert(F.lin(v)===null,"kernel point");
  return {K,nodes,dict,B}
 }
 function lift(v,I,F,target){let e=I.dict.get(key(F.add(target,F.neg(F.lin(v)))));assert(e,"unreachable prefix point");let w=e.v.reduce((s,c,i)=>sum(s,I.B[i],c),v);assert(key(F.lin(w))===key(target),"lift");return w}

 function member(v,B){v=v.slice();for(let i=0;i<B.length;i++){if(v[i]%B[i][i])return false;v=sum(v,B[i],-v[i]/B[i][i])}return v.every(x=>x===0n)}
 function congruence(Fs,vs){let p=Fs[0].p,w=Fs.map((F,i)=>{let x=F.ratio(F.lin(vs[i]));return x===p?[1,0]:[x,1]});return M(w.reduce((s,x)=>s*x[0],1)-w.reduce((s,x)=>s*x[1],1),p)===0}
 function counts(axes,p){
  let gen=2,lg;for(;gen<p;gen++){lg=Array(p).fill(-1);let x=1,k=0;while(lg[x]===-1){lg[x]=k++;x=x*gen%p}if(k===p-1)break}assert(gen<p,"primitive root");
  const calc=dedup=>{let H=axes.map(A=>{let h=Array(p+1).fill(0);for(let x of A)h[x]++;if(dedup)h=h.map(x=>+!!x);return h});
   let ns=H.map(h=>h.reduce((a,b)=>a+b,0)),z=H.map(h=>h[0]),inf=H.map(h=>h[p]),prod=a=>a.reduce((s,x)=>s*x,1);
   let n=prod(ns)-prod(ns.map((x,i)=>x-z[i]))-prod(ns.map((x,i)=>x-inf[i]))+prod(ns.map((x,i)=>x-z[i]-inf[i]));
   let logs=H.map(h=>{let a=[];for(let x=1;x<p;x++)if(h[x])a.push([lg[x],h[x]]);return a}),last=Array(p-1).fill(0);for(let [k,c] of logs[2])last[k]=c;
   for(let [i,a] of logs[0])for(let [j,b] of logs[1])n+=a*b*last[M(-i-j,p-1)];
   return n};
  return [calc(false),calc(true)]
 }
 let B=gs.map(g=>hnf(g.T,g.r)),initial=B.map(v=>v.map(w=>w.slice())),results=[],dead=0,total=0,cache=meta.prefix.map(p=>gs.map(g=>field(p,g)));
 for(let k=0;k<steps.length;k++){let step=steps[k],p=step.p,Fs=cache[k],Is=B.map((v,i)=>quotient(v,Fs[i])),K=Is.map(I=>I.K),n=0,m=0,d=0;
  assert(K.every((v,i)=>index(v)===BigInt(meta.stageK[k].index[i])),"stage index");
  assert(Is.every((I,i)=>I.nodes.length===meta.stageK[k].image_sizes[i]),"image size");
  for(const c of step.counts){let vs=c.vs.map(v=>v.map(BigInt));
   assert(vs.every((v,i)=>member(sum(v,gs[i].S[i===0?c.coset:0],-1n),initial[i])),"native coset");
   assert(c.prior_points.length===k,"history length");
   for(let h=0;h<k;h++){assert(cache[h].every((F,i)=>key(F.lin(vs[i]))===key(c.prior_points[h][i])),"point mismatch");assert(congruence(cache[h],vs),"bad prefix")}
   let A=Is.map((I,i)=>{let F=Fs[i],P=F.lin(vs[i]);return I.nodes.map(e=>F.ratio(F.add(P,e.P)))});
   let [a,b]=counts(A,p);assert(a===c.point_triples&&b===c.ratio_triples,"count mismatch at "+p);n+=a;m+=b;if(!a)d++;
  }
  for(let i=0;i<3;i++){let L=meta.stageK[k].kernels[i].map(v=>v.map(BigInt));assert(index(L)===index(K[i])&&L.every(v=>member(v,K[i])),"kernel mismatch")}
  results.push({p,parents:step.counts.length,point_triples:n,ratio_triples:m,excluded:d});dead+=d;total+=step.counts.length;B=K;
 }
 let final=meta.checks.map(c=>{let vs=c.vs.map(v=>v.map(BigInt));
  assert(vs.every((v,i)=>member(sum(v,gs[i].S[i===0?c.coset:0],-1n),initial[i])),"final native");
  assert(cache.every(Fs=>congruence(Fs,vs)),"final congruence");
  assert(cache.every((Fs,k)=>Fs.every((F,i)=>key(F.lin(vs[i]))===key(c.history[k][i]))),"final history");
  let bad=c.fresh.filter(x=>!congruence(gs.map(g=>field(x.p,g)),vs)).map(x=>x.p);
  assert(c.fresh.every(x=>x.ok===!bad.includes(x.p)),"fresh disagreement");
  return {coset:c.coset,first_failed_prime:bad[0]??null,fresh_pass:c.fresh.filter(x=>x.ok).map(x=>x.p)}
 });
 return {algorithm:"Independent BFS Schreier-HNF kernels, cyclic discrete-log convolution plus exact zero/infinity inclusion-exclusion, direct coefficient verification",results,total_parent_counts:total,excluded_affine_classes:dead,final};
}
