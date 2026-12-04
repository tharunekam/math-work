function lift24(files,J,P){
 const A=(x,m)=>{if(!x)throw Error(m)},mod=(x,p)=>(x%p+p)%p,mb=(x,p)=>(x%p+p)%p,R=n=>Array.from({length:n},(_,i)=>i),zero=n=>R(n).map(()=>0n),key=P=>P?P.join(","):"O",add=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),lin=(v,B)=>v.reduce((s,x,i)=>add(s,B[i],x),zero(B[0].length)),mat=s=>s.slice(1,-1).split(";").map(v=>v.split(",").map(x=>BigInt(x.trim()))),abs=x=>x<0n?-x:x;
 const axes=[7,9,10].map((n,a)=>{let lines=files[`gram${n}.log`].split("\n"),U=mat(lines[0]),M=mat(lines[1]),l=JSON.parse(files[`local${n}.json`]),T=l.kernel.map(v=>U.map(row=>dot(row,v.map(BigInt))));return {n,M,d:BigInt(files[`base${n}.json`].match(/"D"\s*:\s*(\d+)/)[1]),G:JSON.parse(files[`base${n}.json`]).ordinary,K:J.eleven.axes[a].native_kernel.map(v=>lin(v.map(BigInt),T))}});
 function det(B){let m=B.map(v=>v.slice()),n=m.length,prev=1n,sgn=1n;for(let k=0;k<n-1;k++){let i=m.findIndex((v,i)=>i>=k&&v[k]);if(i<0)return 0n;if(i!==k){[m[i],m[k]]=[m[k],m[i]];sgn=-sgn}let t=m[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let z=m[i][j]*t-m[i][k]*m[k][j];A(z%prev===0n,"Bareiss");m[i][j]=z/prev}for(let i=k+1;i<n;i++)m[i][k]=0n;prev=t}return sgn*m[n-1][n-1]}
 function hnf(B){let C=B.map(v=>v.slice()),n=C.length;for(let i=0;i<n;i++){let k=C.findIndex((v,j)=>j>=i&&v[i]);A(k>=i,"rank");[C[i],C[k]]=[C[k],C[i]];for(let j=i+1;j<n;j++)while(C[j][i]){let q=C[i][i]/C[j][i];C[i]=add(C[i],C[j],-q);[C[i],C[j]]=[C[j],C[i]]}if(C[i][i]<0n)C[i]=C[i].map(x=>-x);for(let j=0;j<i;j++)C[j]=add(C[j],C[i],-(C[j][i]-mb(C[j][i],C[i][i]))/C[i][i])}A(abs(det(C))===abs(det(B)),"HNF determinant");return C}
 function center(v,B){for(let i=0;i<B.length;i++){let d=B[i][i],r=mb(v[i],d);if(r*2n>d)r-=d;v=add(v,B[i],-(v[i]-r)/d)}return v}
 function field(g,p){
  let d=Number(g.d%BigInt(p));A(d&&p>3,"good prime "+p);let pow=(a,k)=>{let b=1;while(k){if(k&1)b=b*a%p;a=a*a%p;k>>=1}return b},inv=x=>{A(x,"inverse");return pow(x,p-2)};
  let sq=R(p).map(()=>[]);for(let y=0;y<p;y++)sq[y*y%p].push(y);
  let C=[null];for(let x=0;x<p;x++)for(let y of sq[mod(x*x*x-432*d*d,p)])C.push([x,y]);let ids=new Map(C.map((v,i)=>[key(v),i])),N=C.length;
  function plus(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=C[P],[z,w]=C[Q];if(x===z&&mod(y+w,p)===0)return 0;let m=mod((x===z?3*x*x:w-y)*inv(mod(x===z?2*y:z-x,p)),p),u=mod(m*m-x-z,p),v=mod(m*(x-u)-y,p),i=ids.get(key([u,v]));A(i!==undefined,"curve");return i}
  let neg=P=>P?ids.get(key([C[P][0],mod(-C[P][1],p)])):0;
  function mul(P,n){n=Number(mb(BigInt(n),BigInt(N)));let Q=0;while(n){if(n&1)Q=plus(Q,P);P=plus(P,P);n>>=1}return Q}
  let G=g.G.map(P=>{let z=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!z[0][1]){A(!z[1][1],"pole");return 0}let i=ids.get(key(z.map(([a,b])=>mod(a*inv(b),p))));A(i!==undefined,"point");return i});
  let ev=v=>v.reduce((q,n,i)=>plus(q,mul(G[i],n)),0),ratio=P=>P?[mod(36*d+C[P][1],p),mod(36*d-C[P][1],p)]:[p-1,1];return {p,N,C,plus,neg,ev,ratio};
 }
 const ps=P.primes,old=J.eleven.primes,extras=R(500).filter(p=>p>=67&&p>1&&R(Math.floor(Math.sqrt(p))+1).slice(2).every(q=>p%q)&&axes.every(g=>g.d%BigInt(p))&&!ps.includes(p)&&!old.includes(p));
 const F=new Map([...new Set([...old,...ps,...extras])].map(p=>[p,axes.map(g=>field(g,p))]));
 function restrict(B,f){
  let n=B.length,H=B.map(f.ev),L=new Map([[0,zero(n)]]),rels=[],orders=[];
  for(let j=0;j<n;j++){let q=H[j],v=q,k=1;while(!L.has(v)){v=f.plus(v,q);A(++k<=f.N,"relative order")}
   let e=zero(n);e[j]=BigInt(k);rels.push(add(e,L.get(v),-1n));orders.push(k);let entries=[...L.entries()];v=0;
   for(let t=1;t<k;t++){v=f.plus(v,q);for(let [z,w] of entries){let u=f.plus(z,v);A(!L.has(u),"coset collision");let c=w.slice();c[j]+=BigInt(t);L.set(u,c)}}}
  let C=hnf(rels.map(v=>lin(v,B)));A(abs(det(C))===abs(det(B))*BigInt(L.size),"kernel index");A(C.every(v=>!f.ev(v)),"kernel zero");for(let [q,w] of L)A(f.ev(lin(w,B))===q,"representative");
  return {B,C,L,orders};
 }
 let chains=axes.map((g,a)=>{let B=hnf(g.K),res=[];for(let p of ps){let t=restrict(B,F.get(p)[a]);res.push(t);B=t.C}A([...old,...ps].every(p=>B.every(v=>!F.get(p)[a].ev(v))),"complete kernel");return res});
 function reduce(B,g){let C=B.map(v=>v.slice()),n=C.length,M=g.M.map(v=>v.map(x=>Number(x)/1e7)),ip=(a,b)=>a.reduce((s,x,i)=>s+x*M[i].reduce((t,y,j)=>t+y*b[j],0),0),score=v=>dot(v,g.M.map(row=>dot(row,v)));let mu,star,norm;
  function gs(){mu=[];star=[];norm=[];for(let i=0;i<n;i++){let v=C[i].map(Number),w=v.slice(),a=[];for(let j=0;j<i;j++){let q=ip(v,star[j])/norm[j];a.push(q);w=w.map((x,k)=>x-q*star[j][k])}mu.push(a);star.push(w);norm.push(ip(w,w));A(Number.isFinite(norm[i])&&norm[i]>0,"Gram")}}
  try{gs();let k=1,t=0;while(k<n){A(++t<20000,"LLL limit");for(let j=k-1;j>=0;j--){let q=Math.round(mu[k][j]);A(Number.isSafeInteger(q),"round");if(q){C[k]=add(C[k],C[j],-BigInt(q));gs()}}if(norm[k]>=(.75-mu[k][k-1]**2)*norm[k-1])k++;else{[C[k],C[k-1]]=[C[k-1],C[k]];gs();k=Math.max(1,k-1)}}A(abs(det(C))===abs(det(B)),"LLL determinant");return {C,score,center(v){let w=v.slice();for(let i=n-1;i>=0;i--){let q=Math.round(ip(w.map(Number),star[i])/norm[i]);if(!Number.isSafeInteger(q))return v;w=add(w,C[i],-BigInt(q))}return score(w)<score(v)?w:v}}}catch(e){return {C:B,score,center:v=>center(v,B),fallback:String(e)}}
 }
 let red=chains.map((c,a)=>reduce(c.at(-1).C,axes[a]));
 const passes=(V,p)=>{let Q=F.get(p).map((f,a)=>f.ratio(f.ev(V[a])));return mod(Q[0][0]*Q[1][0]*Q[2][0]-Q[0][1]*Q[1][1]*Q[2][1],p)===0};
 let rows=[],failed=[];
 for(let [i,s] of P.results.entries()){
  if(!s.pairwiseWitness)continue;
  let V=s.coefficients.map(v=>v.map(BigInt)),W=V.map(v=>zero(v.length)),ok=true;
  for(let j=0;j<ps.length&&ok;j++)for(let a=0;a<3;a++){
   let f=F.get(ps[j])[a],c=chains[a][j],delta=f.plus(s.pairwiseWitness[j][a],f.neg(f.ev(W[a])));
   if(!c.L.has(delta)){failed.push({i,prime:ps[j],axis:a});ok=false;break}
   W[a]=add(W[a],lin(c.L.get(delta),c.B));
   W[a]=center(W[a],c.C);
   A(ps.slice(0,j+1).every((p,k)=>F.get(p)[a].ev(W[a])===s.pairwiseWitness[k][a]),"prefix lift");
  }
  if(!ok)continue;
  let uncentered=V.map((v,a)=>add(v,W[a])),U=uncentered.map((v,a)=>red[a].center(v)),score=U.map((v,a)=>red[a].score(v));
  A(old.every(p=>F.get(p).every((f,a)=>f.ev(U[a])===f.ev(V[a]))),"old point fidelity");
  A(ps.every((p,j)=>F.get(p).every((f,a)=>f.ev(U[a])===f.plus(f.ev(V[a]),s.pairwiseWitness[j][a]))),"new point fidelity");
  A([...old,...ps].every(p=>passes(U,p)),"17 conditions");
  rows.push({i,coset:s.coset,coefficients:U,score,extra:extras.filter(p=>passes(U,p))});
 }
 rows.sort((a,b)=>b.extra.length-a.extra.length||(a.score.reduce((s,x)=>s+x,0n)<b.score.reduce((s,x)=>s+x,0n)?-1:1));
 return JSON.parse(JSON.stringify({scope:"Actual coefficient lifts of selected pairwise witnesses. A failed selected witness does NOT exclude its parent class. Full kernel from exact relative subgroup relations.",primes:[...old,...ps],extras,indices:chains.map(c=>c.map(t=>t.L.size)),kernel:chains.map(c=>c.at(-1).C),reduced_kernel:red.map(x=>x.C),fallback:red.map(x=>x.fallback??null),lifted:rows.length,failed,rows},(_,v)=>typeof v==="bigint"?String(v):v));
}
