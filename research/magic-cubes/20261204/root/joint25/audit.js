function audit25(files,L,D,O,samples){
 const A=(x,m)=>{if(!x)throw Error(m)},mod=(x,p)=>(x%p+p)%p,mb=(x,p)=>(x%p+p)%p,R=n=>Array.from({length:n},(_,i)=>i),key=P=>P?P.join(","):"O";
 const gs=[7,9,10].map(n=>({d:BigInt(files[`base${n}.json`].match(/"D"\s*:\s*(\d+)/)[1]),G:JSON.parse(files[`base${n}.json`]).ordinary}));
 function field(g,p){
  let d=Number(g.d%BigInt(p));A(d&&p>3,"good prime");let inv=Array(p).fill(0);inv[1]=1;for(let i=2;i<p;i++)inv[i]=mod(-Math.floor(p/i)*inv[p%i],p);
  let C=[null],c=mod(-432*d*d,p);for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(mod(y*y-x*x*x-c,p)===0)C.push([x,y]);let ids=new Map(C.map((v,i)=>[key(v),i])),N=C.length;
  // Table-based repeated addition with an alternative slope sign convention.
  function plus(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=C[P],[u,v]=C[Q];if(x===u&&mod(y+v,p)===0)return 0;let m=mod((x===u?-3*x*x:y-v)*inv[mod(x===u?-2*y:x-u,p)],p),z=mod(m*m-x-u,p),w=mod(-y-m*(z-x),p),q=ids.get(key([z,w]));A(q!==undefined,"curve");return q}
  let G=g.G.map(P=>{let z=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!z[0][1]){A(!z[1][1],"pole");return 0}let i=ids.get(key(z.map(([a,b])=>mod(a*inv[b],p))));A(i!==undefined,"point");return i});
  let tab=G.map(q=>{let t=[0];for(let j=1;j<=N;j++)t.push(plus(t[j-1],q));A(!t[N],"Lagrange");return t});
  let ev=v=>v.reduce((q,x,i)=>plus(q,tab[i][Number(mb(BigInt(x),BigInt(N)))]),0);
  let ratio=P=>P?[mod(36*d+C[P][1],p),mod(36*d-C[P][1],p)]:[p-1,1],r=P=>{let [a,b]=ratio(P);return b?a*inv[b]%p:p};
  function subgroup(K){let H=K.map(ev),Q=[0],seen=new Set(Q);for(let i=0;i<Q.length;i++)for(let h of H){let z=plus(Q[i],h);if(!seen.has(z)){seen.add(z);Q.push(z)}}return Q}
  return {p,N,C,plus,ev,ratio,r,inv,subgroup};
 }

 const fixed=[...O.old,...O.primes],extras=O.extras,K=O.kernel,F=new Map([...fixed,...extras].map(p=>[p,gs.map(g=>field(g,p))]));
 const good=(a,b,c,p)=>mod(a[0]*b[0]*c[0]-a[1]*b[1]*c[1],p)===0;
 const passes=(v,p)=>good(...F.get(p).map((f,a)=>f.ratio(f.ev(v[a]))),p);
 for(let p of fixed)A(F.get(p).every((f,a)=>K[a].every(v=>!f.ev(v))),"new kernel preserves fixed");
 for(let p of O.old)A(F.get(p).every((f,a)=>L.kernel[a].every(v=>!f.ev(v))),"old kernel preserves old");
 let orders=gs.map((g,a)=>{let fields=O.primes.map(p=>F.get(p)[a]),gens=L.kernel[a].map(v=>fields.map(f=>f.ev(v))),Q=[[0,0,0]],seen=new Set(["0,0,0"]);for(let i=0;i<Q.length;i++)for(let z of gens){let t=Q[i].map((x,j)=>fields[j].plus(x,z[j])),k=t.join(",");if(!seen.has(k)){seen.add(k);Q.push(t)}}let sizes=fields.map((f,i)=>new Set(Q.map(x=>x[i])).size);A(Q.length===sizes.reduce((s,x)=>s*x,1),"direct product independence");A(String(Q.length)===O.axes[a].imageOrder,"joint image size");return {size:Q.length,local:sizes}});
 let parents=new Map(D.rows.map(s=>[s.id,s])),localCounts=[];
 for(let r of O.results){let s=parents.get(r.id),counts=O.primes.map(p=>{let f=F.get(p),H=f.map((g,a)=>g.subgroup(L.kernel[a])),pts=f.map((g,a)=>H[a].map(h=>g.ratio(g.plus(g.ev(s.coefficients[a]),h))));let n=0;for(let x of pts[0])for(let y of pts[1])for(let z of pts[2])if(good(x,y,z,p))n++;return n});A(counts.reduce((s,n)=>s*BigInt(n),1n)===BigInt(r.exact_joint_points),"direct triple count");localCounts.push({id:r.id,counts})}
 A(samples.length===O.totalLifts,"sample count");
 let rows=samples.map((s,i)=>{let v=s.coefficients,old=parents.get(s.id).coefficients;A(O.old.every(p=>F.get(p).every((f,a)=>f.ev(v[a])===f.ev(old[a]))),"old point fidelity");A(O.primes.every((p,j)=>F.get(p).every((f,a)=>f.ev(v[a])===f.plus(f.ev(old[a]),s.points[j][a]))),"new point fidelity");A(fixed.every(p=>passes(v,p)),"20 conditions");let extra=extras.filter(p=>passes(v,p));A(JSON.stringify(extra)===JSON.stringify(s.extra),"extra recount");return {sample:i,id:s.id,coset:s.coset,coefficients:v,score:s.score,extra,dead:[]}});
 let stats=[];
 for(let p of extras){let f=F.get(p),H=f.map((g,a)=>g.subgroup(K[a])),cache=new Map(),excluded=0;
  for(let s of rows){let pts=f.map((g,a)=>{let v=g.ev(s.coefficients[a]);return H[a].map(h=>g.plus(v,h))}),id=pts.map(x=>Math.min(...x)).join(",");
   if(!cache.has(id)){let Q=pts.map((v,a)=>v.map(f[a].r)),C=Array(p+1).fill(0);for(let z of Q[2])C[z]++;let n=0;for(let x of Q[0])for(let y of Q[1])n+=x===0&&y===p||x===p&&y===0?Q[2].length:C[x===0||y===0?p:x===p||y===p?0:f[0].inv[x*y%p]];
    if(!n){let z=0;for(let x of pts[0])for(let y of pts[1])for(let w of pts[2])if(good(f[0].ratio(x),f[1].ratio(y),f[2].ratio(w),p))z++;A(!z,"independent zero")}
    cache.set(id,n)
   }if(!cache.get(id)){s.dead.push(p);excluded++}
  }
  stats.push({p,imageSizes:H.map(v=>v.length),excluded,uniqueTests:cache.size})
 }
 let alive=rows.filter(s=>!s.dead.length),aliveIds=new Set(alive.map(s=>s.id)),score=s=>s.score.map(BigInt).reduce((a,b)=>a+b,0n);alive.sort((a,b)=>b.extra.length-a.extra.length||(score(a)<score(b)?-1:1));
 return {scope:"Independent direct group enumeration and homogeneous triple counts; all sample points checked; individual extra-prime exclusions apply to marked 20-prime subclasses only.",fixed,extras,orders,localCounts,verified:rows.length,dead:rows.length-alive.length,alive:alive.length,parentsWithSurvivingSample:aliveIds.size,stats,rows:rows.map(({coefficients,score,...r})=>r),survivors:alive}
}
