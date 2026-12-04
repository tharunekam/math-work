function jointAudit(files,meta){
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


 const primes=[71,251],B=meta.stageK.at(-1).kernels.map(K=>K.map(v=>v.map(BigInt))),F=gs.map(g=>primes.map(p=>field(p,g)));
 function prodImage(i){let fs=F[i],G=B[i].map(v=>fs.map(f=>f.lin(v))),nodes=[[null,null]],key2=P=>P.map(key).join("|"),seen=new Set([key2(nodes[0])]);for(let t=0;t<nodes.length;t++)for(let g of G){let Q=fs.map((f,j)=>f.add(nodes[t][j],g[j])),s=key2(Q);if(!seen.has(s)){seen.add(s);nodes.push(Q)}}return nodes}
 let I=gs.map((_,i)=>prodImage(i));
 const ok=(a,p)=>{let v=a.map(x=>x===p?[1,0]:[x,1]);return M(v.reduce((s,x)=>s*x[0],1)-v.reduce((s,x)=>s*x[1],1),p)===0};
 const results=[4,6].map(caseId=>{let V=meta.checks[caseId].vs.map(v=>v.map(BigInt)),A=I.map((Q,i)=>{let fs=F[i],S=fs.map(f=>f.lin(V[i]));return Q.map(P=>fs.map((f,j)=>f.ratio(f.add(S[j],P[j]))))});
  let n=0,m=0,t=0,firstOnly=0,secondOnly=0;for(let a of A[0])for(let b of A[1])for(let c of A[2]){t++;let x=ok([a[0],b[0],c[0]],71),y=ok([a[1],b[1],c[1]],251);n+=+x;m+=+y;firstOnly+=+(x&&!y);secondOnly+=+(y&&!x);assert(!(x&&y),"joint witness")}
  assert(n>0&&m>0,"not genuinely joint");return {case:caseId,product_image_sizes:I.map(x=>x.length),point_triples:t,pass71:n,pass251:m,pass_both:0,firstOnly,secondOnly};
 });
 return {algorithm:"Direct breadth-first closure in the product E(F71) × E(F251), then exhaustive homogeneous product tests; no sequential quotient, no LLL.",results};
}
