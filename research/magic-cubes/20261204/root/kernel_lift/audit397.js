function audit397(files){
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
 let prior=read("product_audit.json").last_three_affine_cases,first=prior[0],v0=first.initial_z.map(BigInt).reduce((v,c,i)=>sum(v,gs[0].T[i],c),gs[0].S[8]),prefix=[11,17,29,311,317,347,353,359,307,313],results=[];
 for(let j=0;j<3;j++){
  let vs=[v0,...first.ordinary_pair.map(v=>v.map(BigInt))],axes=[];
  for(let i=0;i<3;i++){
   let g=gs[i],B=hnf(g.T,g.r),sizes=[],points=[];
   for(let k=0;k<prefix.length;k++){let p=prefix[k],F=field(p,g),I=quotient(B,F),target=i===0&&k>=8?prior[j].prefix_targets[k-8].Q:F.lin(vs[i]);vs[i]=lift(vs[i],I,F,target);B=I.K;sizes.push(I.nodes.length);points.push(key(target));for(let h=0;h<=k;h++){let E=field(prefix[h],g);assert(key(E.lin(vs[i]))===points[h],"prefix changed");assert(B.every(v=>E.lin(v)===null),"kernel prefix changed")}}
   const F=field(397,g),I=quotient(B,F),P=F.lin(vs[i]),ratios=[...new Set(I.nodes.map(e=>F.ratio(F.add(P,e.P))))].sort((a,b)=>a-b);axes.push({rank:g.r,indices:sizes,index:index(B),prefix_points:points,kernel:B,shift:vs[i],projection_order:I.nodes.length,ratios});
  }
  // Enumerate homogeneous product directly, no modular inverse join.
  let matches=[];for(let a of axes[0].ratios)for(let b of axes[1].ratios)for(let c of axes[2].ratios){let v=[a,b,c].map(x=>x===397?[1,0]:[x,1]);if(M(v.reduce((s,x)=>s*x[0],1)-v.reduce((s,x)=>s*x[1],1),397)===0)matches.push([a,b,c])}
  assert(matches.length===0,"unexpected compatible triple");results.push({branch:j,axes,matches,ratio_triples_tested:axes.reduce((s,a)=>s*a.ratios.length,1)})
 }
 return JSON.parse(JSON.stringify({scope:"Independent Schreier-edge integer row-Hermite computation from full native coset lattices. All coefficient shifts preserving each exact reduction point in the ten-prime prefix of each marked branch are excluded at 397. Not an exclusion of other prefix point triples or general rational rows.",prefix,prime:397,results,input_blobs:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,v.blob]))},(_,v)=>typeof v==="bigint"?String(v):v));
}
