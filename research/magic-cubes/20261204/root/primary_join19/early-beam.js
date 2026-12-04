function coupledBeam(files){
 const mod=(x,p)=>(x%p+p)%p, mb=(x,m)=>(x%m+m)%m, range=n=>Array.from({length:n},(_,i)=>i),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),mv=(A,v)=>A.map(r=>dot(r,v)),trans=A=>A[0].map((_,i)=>A.map(r=>r[i])),av=(a,b,k=1n)=>a.map((x,i)=>x+k*b[i]),zero=n=>range(n).map(()=>0n),scale=(a,k)=>a.map(x=>x*k),assert=(x,m)=>{if(!x)throw Error(m)},key=P=>P?P.join(","):"O";
 const mat=s=>s.trim().slice(1,-1).split(";").map(r=>r.split(",").map(x=>BigInt(x.trim()))),read=n=>JSON.parse(files[n].text);
 const gs=[7,9,10].map(r=>{let b=read(`base${r}.json`),l=read(`local${r}.json`),U=mat(files[`gram${r}.log`].text.split("\n")[0]),H=trans(l.kernel.map(v=>v.map(BigInt))),T=trans(H).map(v=>mv(U,v)),S=(r===7?l.representatives:[l.coset]).map(v=>mv(U,v.map(BigInt)));return {r,D:BigInt(files[`base${r}.json`].text.match(/"D"\s*:\s*(\d+)/)[1]),G:b.ordinary,T,S}});
 function field(p,g){
  const inv=Array(p).fill(0);inv[1]=1;for(let a=2;a<p;a++)inv[a]=mod(-Math.floor(p/a)*inv[p%a],p);
  const d=Number(g.D%BigInt(p));assert(d,"bad prime");
  function add(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q;if(x===u&&mod(y+v,p)===0)return null;let m=mod((x===u?3*x*x:v-y)*inv[mod(x===u?2*y:u-x,p)],p),a=mod(m*m-x-u,p);return [a,mod(m*(x-a)-y,p)]}
  const neg=P=>P&&[P[0],mod(-P[1],p)];
  function mul(P,n){if(n<0n)return mul(neg(P),-n);let Q=null;while(n){if(n&1n)Q=add(Q,P);P=add(P,P);n>>=1n}return Q}
  function red(P){let [x,y]=P.map(s=>{let [a,b="1"]=s.split("/");return [Number(mb(BigInt(a),BigInt(p))),Number(mb(BigInt(b),BigInt(p)))]});if(!x[1]){assert(!y[1],"pole mismatch");return null}assert(y[1],"pole mismatch");return [mod(x[0]*inv[x[1]],p),mod(y[0]*inv[y[1]],p)]}
  const G=g.G.map(red);for(let P of G)if(P)assert(mod(P[1]**2-P[0]**3+432*d*d,p)===0,"off curve");
  const lin=v=>v.reduce((P,n,i)=>add(P,mul(G[i],n)),null);
  function ratio(P){if(!P)return p-1;let a=mod(36*d+P[1],p),b=mod(36*d-P[1],p);assert(a||b,"bad ratio");return b?mod(a*inv[b],p):p}
  return {p,inv,add,neg,mul,lin,ratio}
 }
 function gram(B){let V=B.map(b=>b.map(Number)),S=[],mu=[],norm=[];const ip=(a,b)=>a.reduce((t,x,i)=>t+x*b[i],0);for(let v of V){let w=v.slice(),r=[];for(let j=0;j<S.length;j++){let t=ip(v,S[j])/norm[j];r.push(t);w=w.map((x,k)=>x-t*S[j][k])}let n=ip(w,w);assert(n>0&&Number.isFinite(n),"Gram");S.push(w);mu.push(r);norm.push(n)}return {S,mu,norm,ip}}
 function lll(B){B=B.map(v=>v.slice());let k=1,it=0;while(k<B.length){assert(++it<10000,"LLL limit");let G=gram(B);for(let j=k-1;j>=0;j--){let q=Math.round(G.mu[k][j]);assert(Number.isSafeInteger(q),"round");if(q){B[k]=av(B[k],B[j],-BigInt(q));G=gram(B)}}if(G.norm[k]>=(.75-G.mu[k][k-1]**2)*G.norm[k-1])k++;else{[B[k],B[k-1]]=[B[k-1],B[k]];k=Math.max(1,k-1)}}return B}
 function short(v,B,G=gram(B)){let w=v.map(Number);for(let j=B.length-1;j>=0;j--){let n=Math.round(G.ip(w,G.S[j])/G.norm[j]);assert(Number.isSafeInteger(n),"Babai");v=av(v,B[j],-BigInt(n));w=v.map(Number)}return v}
 const score=v=>dot(v,v);
 function det(A){A=A.map(r=>r.slice());let d=1n,n=A.length;for(let k=0;k<n-1;k++){let j=k;while(j<n&&!A[j][k])j++;assert(j<n,"singular");[A[k],A[j]]=[A[j],A[k]];let a=A[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let x=A[i][j]*a-A[i][k]*A[k][j];assert(x%d===0n,"det");A[i][j]=x/d}for(let i=k+1;i<n;i++)A[i][k]=0n;d=a}let x=A[n-1][n-1];return x<0n?-x:x}
 function image(B,F){let n=B.length,P=B.map(F.lin),dict=new Map([["O",{P:null,v:zero(n)}]]),entries=[...dict.values()],rel=[];for(let i=0;i<n;i++){let Q=null,k=0;do{Q=F.add(Q,P[i]);assert(++k<2*F.p+10,"order limit")}while(!dict.has(key(Q)));let w=scale(dict.get(key(Q)).v,-1n);w[i]+=BigInt(k);rel.push(w);let old=entries.slice(),R=null;for(let j=1;j<k;j++){R=F.add(R,P[i]);for(let e of old){let T=F.add(e.P,R),v=e.v.slice();v[i]+=BigInt(j);assert(!dict.has(key(T)),"normal form duplicate");let z={P:T,v};dict.set(key(T),z);entries.push(z)}}}
  let K=lll(rel.map(w=>w.reduce((v,c,i)=>av(v,B[i],c),zero(n))));assert(det(K)===det(B)*BigInt(entries.length),"index");for(let v of K)assert(F.lin(v)===null,"kernel");for(let e of entries){let Q=e.v.reduce((s,c,i)=>F.add(s,F.mul(P[i],c)),null);assert(key(Q)===key(e.P),"image rep");for(let R of P)assert(dict.has(key(F.add(e.P,R))),"not closed")}
  return {K,entries,dict,B}
 }
 function lift(v,I,F,Q){let e=I.dict.get(key(F.add(Q,F.neg(F.lin(v)))));if(!e)return null;let w=short(e.v.reduce((s,c,i)=>av(s,I.B[i],c),v),I.K);assert(key(F.lin(w))===key(Q),"lift");return w}

 const prefix=[71,251,107,79,11,17,397,311,317,359,307,313,29,347,353,61,67,97,103,127,163,211,229,241];
 const width=6;
 let Bs=gs.map(g=>lll(g.T)), beam=gs[0].S.map((s,j)=>({j,vs:[s,gs[1].S[0],gs[2].S[0]],history:[]}));
 const fields=new Map(),steps=[],dead=[],stageK=[];
 function getFields(p){if(!fields.has(p))fields.set(p,gs.map(g=>field(p,g)));return fields.get(p)}
 function ok(r,p){let w=r.map(x=>x===p?[1,0]:[x,1]);return mod(w.reduce((s,x)=>s*x[0],1)-w.reduce((s,x)=>s*x[1],1),p)===0}
 function compare(a,b){return a.h<b.h?-1:a.h>b.h?1:0}
 function insert(list,a,n){if(list.length>=n&&compare(a,list[list.length-1])>=0)return;list.push(a);list.sort(compare);if(list.length>n)list.pop()}
 for(let p of prefix){
  let Fs=getFields(p),Is=Bs.map((B,i)=>image(B,Fs[i])),newB=Is.map(I=>I.K),Gs=newB.map(gram),byCoset=gs[0].S.map(()=>[]),counts=[];
  stageK.push({p,index:newB.map(det),kernels:newB,image_sizes:Is.map(I=>I.entries.length)});
  for(const A of beam){
   const opts=Is.map((I,i)=>{let F=Fs[i],P=F.lin(A.vs[i]),M=new Map();
    for(let e of I.entries){
     let Q=F.add(P,e.P),r=F.ratio(Q),v=short(e.v.reduce((s,c,j)=>av(s,I.B[j],c),A.vs[i]),I.K,Gs[i]);
     assert(key(F.lin(v))===key(Q),"lift");
     let h=score(v),prev=M.get(r);if(!prev)M.set(r,{r,v,h,Q,n:1});else {prev.n++;if(h<prev.h)M.set(r,{r,v,h,Q,n:prev.n})}
    }return M});
   let count=0,best=[],pcount=0;
   const consider=(a,b,c)=>{assert(ok([a.r,b.r,c.r],p),"join");count+=a.n*b.n*c.n;pcount++;let h=a.h+b.h+c.h;
    if(best.length<width||h<best[best.length-1].h)insert(best,{j:A.j,h,vs:[a.v,b.v,c.v],history:[...A.history,[a.Q,b.Q,c.Q]]},width)};
   for(let b of opts[1].values())for(let c of opts[2].values()){
    let x=b.r,y=c.r;if(x===0&&y===p||x===p&&y===0){for(let a of opts[0].values())consider(a,b,c);continue}
    let r=x===0||y===0?p:x===p||y===p?0:Fs[0].inv[x*y%p],a=opts[0].get(r);if(a)consider(a,b,c)
   }
   counts.push({coset:A.j,prior_points:A.history,vs:A.vs,point_triples:count,ratio_triples:pcount});
   if(count===0)dead.push({p,coset:A.j,vs:A.vs,history:A.history});
   for(let c of best){for(let k=0;k<c.history.length;k++){let F0=getFields(prefix[k]);assert(F0.every((F,i)=>key(F.lin(c.vs[i]))===key(c.history[k][i])),"prior point changed");assert(ok(F0.map((F,i)=>F.ratio(c.history[k][i])),prefix[k]),"prior product")}insert(byCoset[A.j],c,width)}
  }
  beam=byCoset.flat();Bs=newB;
  steps.push({p,counts,beam_size:beam.length,cosets:byCoset.map(a=>a.length),min_score:beam.length?beam.slice().sort(compare)[0].h:null});
  if(!beam.length)break;
 }
 let fresh=[331,337,349,367,373,379,383,389,401,409,419,421,431,433,439].filter(p=>!prefix.includes(p)&&gs.every(g=>g.D%BigInt(p)!==0n));
 const checks=beam.map(A=>({coset:A.j,vs:A.vs,score:A.h,history:A.history,fresh:fresh.map(p=>{let Fs=getFields(p),r=Fs.map((F,i)=>F.ratio(F.lin(A.vs[i])));return {p,r,ok:ok(r,p)}})}));
 const js=x=>JSON.parse(JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v));
 return js({scope:"Beam over varied full reduction points, exact conditional group counts and lattice kernels. Width six per native rank-seven coset, one shortest representative per ratio during selection. Nonexhaustive across choices; zero conditional counts exclude entire recorded affine class.",input_blobs:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,v.blob])),prefix,width,steps,stageK,dead,checks});
}
