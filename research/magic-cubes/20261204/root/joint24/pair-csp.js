function joint24(files,J,S){
 const A=(c,m)=>{if(!c)throw Error(m)},mod=(n,p)=>(n%p+p)%p,mb=(n,p)=>(n%p+p)%p, dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),mat=s=>s.slice(1,-1).split(";").map(v=>v.split(",").map(x=>BigInt(x.trim()))),key=P=>P?P.join(","):"O",R=n=>Array.from({length:n},(_,i)=>i),lin=(v,B)=>R(B[0].length).map(i=>v.reduce((s,x,j)=>s+x*B[j][i],0n));
 const gs=[7,9,10].map((n,a)=>{let U=mat(files[`gram${n}.log`].split("\n")[0]),l=JSON.parse(files[`local${n}.json`]),T=l.kernel.map(v=>U.map(row=>dot(row,v.map(BigInt))));return {d:BigInt(files[`base${n}.json`].match(/"D"\s*:\s*(\d+)/)[1]),G:JSON.parse(files[`base${n}.json`]).ordinary,K:J.eleven.axes[a].native_kernel.map(v=>lin(v.map(BigInt),T))}});
 const ps=[67,97,229,313,397,439];
 function field(g,p){
  let d=Number(g.d%BigInt(p));A(d&&p>3,"good prime");let inv=Array(p).fill(0);inv[1]=1;for(let i=2;i<p;i++)inv[i]=mod(-Math.floor(p/i)*inv[p%i],p);
  let curve=[null],c=mod(-432*d*d,p);for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(mod(y*y-x*x*x-c,p)===0)curve.push([x,y]);
  let ids=new Map(curve.map((P,i)=>[key(P),i])),N=curve.length;
  const plus=(i,j)=>{if(!i)return j;if(!j)return i;let [x,y]=curve[i],[u,v]=curve[j];if(x===u&&mod(y+v,p)===0)return 0;let m=mod((x===u?3*x*x:v-y)*inv[mod(x===u?2*y:u-x,p)],p),z=mod(m*m-x-u,p),q=ids.get(key([z,mod(m*(x-z)-y,p)]));A(q!==undefined,"curve");return q};
  const G=g.G.map(P=>{let z=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!z[0][1]){A(!z[1][1],"pole");return 0}let i=ids.get(key(z.map(([a,b])=>mod(a*inv[b],p))));A(i!==undefined,"basis on curve");return i});
  const tabs=G.map(P=>{let t=[0];for(let i=1;i<=N;i++)t.push(plus(t[i-1],P));A(t[N]===0,"group order");return t});
  const ev=v=>v.reduce((P,n,i)=>plus(P,tabs[i][Number(mb(BigInt(n),BigInt(N)))]),0);
  const ratio=P=>{if(!P)return p-1;let y=curve[P][1],a=mod(36*d+y,p),b=mod(36*d-y,p);A(a||b,"nonzero projective");return b?a*inv[b]%p:p};
  const gen=g.K.map(ev),H=[0],seen=new Set(H);for(let i=0;i<H.length;i++)for(let j of gen){let z=plus(H[i],j);if(!seen.has(z)){seen.add(z);H.push(z)}}
  return {p,N,curve,plus,ev,ratio,gen,H,inv};
 }
 let fs=ps.map(p=>gs.map(g=>field(g,p))),pairs=[];
 for(let i=0;i<ps.length;i++)for(let j=i+1;j<ps.length;j++){
  let axes=R(3).map(a=>{let f=fs[i][a],g=fs[j][a],N=g.N,encode=(x,y)=>x*N+y,gen=f.gen.map((x,k)=>[x,g.gen[k]]),L=[0],seen=new Set(L);
   for(let k=0;k<L.length;k++){let x=Math.floor(L[k]/N),y=L[k]%N;for(let [u,v] of gen){let z=encode(f.plus(x,u),g.plus(y,v));if(!seen.has(z)){seen.add(z);L.push(z)}}}
   let rows=new Map();for(let z of L){let x=Math.floor(z/N),y=z%N;if(!rows.has(x))rows.set(x,[]);rows.get(x).push(y)}
   let X=new Map(),Y=new Map(),sig=new Map();for(let [x,ys] of rows){let k=ys.sort((a,b)=>a-b).join(",");if(!sig.has(k))sig.set(k,sig.size);let l=sig.get(k);X.set(x,l);for(let y of ys){A(!Y.has(y)||Y.get(y)===l,"fiber partition");Y.set(y,l)}}
   A(X.size===f.H.length&&Y.size===g.H.length&&L.length*sig.size===X.size*Y.size,"exact Goursat index");
   // Independent membership check of the entire rectangular-fiber representation.
   for(let x of f.H)for(let y of g.H)A(seen.has(encode(x,y))===(X.get(x)===Y.get(y)),"fiber equivalence");
   return {X,Y,index:sig.size,order:L.length};
  });
  if(axes.some(t=>t.index>1))pairs.push({i,j,axes});
 }
 const links=R(ps.length).map(i=>pairs.map((p,k)=>({p,k})).filter(({p})=>p.i===i||p.j===i));
 function label(t,i,p){return t.map((x,a)=>(p.i===i?p.axes[a].X:p.axes[a].Y).get(x)).join(",")}
 const match=(x,y,z,p,inv)=>x===0&&y===p||x===p&&y===0||z===(x===0||y===0?p:x===p||y===p?0:inv[x*y%p]);
 const results=[];let totalNodes=0;
 for(let s of S.survivors){
  let domains=fs.map((F,i)=>{let p=ps[i],O=F.map((f,a)=>{let base=f.ev(s.coefficients[a]);return f.H.map(x=>({x,r:f.ratio(f.plus(base,x))}))}),T=[];
   for(let a of O[0])for(let b of O[1])for(let c of O[2])if(match(a.r,b.r,c.r,p,F[0].inv)){let t=[a.x,b.x,c.x];T.push({t,l:Object.fromEntries(links[i].map(({p,k})=>[k,label(t,i,p)]))})}
   A(T.length,"single prime survivor");return T;
  });
  let before=domains.map(d=>d.length);
  function prune(D){let change=true;while(change){change=false;for(let k=0;k<pairs.length;k++){let {i,j}=pairs[k],L=new Set(D[i].map(t=>t.l[k])),M=new Set(D[j].map(t=>t.l[k]));let x=D[i].filter(t=>M.has(t.l[k])),y=D[j].filter(t=>L.has(t.l[k]));if(x.length!==D[i].length||y.length!==D[j].length)change=true;D[i]=x;D[j]=y;if(!x.length||!y.length)return false}}return true}
  let nodes=0;
  function dfs(D){nodes++;if(!prune(D))return null;let i=-1,best=Infinity,groups=null;for(let j=0;j<D.length;j++){let m=new Map();for(let t of D[j]){let k=JSON.stringify(t.l);if(!m.has(k))m.set(k,[]);m.get(k).push(t)}if(m.size>1&&m.size<best){i=j;best=m.size;groups=m}}if(i<0)return D.map(d=>d[0].t);for(let t of groups.values()){let E=D.slice();E[i]=t;let w=dfs(E);if(w)return w}return null}
  let nonempty=prune(domains),after=domains.map(d=>d.length),w=nonempty?dfs(domains):null;totalNodes+=nodes;
  if(w)for(let p of pairs)A(label(w[p.i],p.i,p)===label(w[p.j],p.j,p),"pair witness");
  results.push({coset:s.coset,targets:s.targets,before,after,nodes,pairwiseWitness:w,coefficients:s.coefficients});
 }
 return {scope:"Exact necessary pairwise compatibility on six fresh primes, conditioned on the 175 checkpoint23 marked eleven-prime classes; pairwise feasibility not asserted sufficient for simultaneous lifting.",primes:ps,pairs:pairs.map(({i,j,axes})=>({p:ps[i],q:ps[j],indices:axes.map(x=>x.index),orders:axes.map(x=>x.order)})),screened:results.length,excluded:results.filter(x=>!x.pairwiseWitness).length,totalNodes,results};
}
