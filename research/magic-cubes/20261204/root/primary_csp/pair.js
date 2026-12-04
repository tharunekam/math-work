function pairScan(files,meta,residual){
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


 const B=meta.stageK.at(-1).kernels.map(K=>K.map(v=>v.map(BigInt))),V=meta.checks.map(c=>c.vs.map(v=>v.map(BigInt)));
 function close(F,K){let P=K.map(F.lin),nodes=[null],seen=new Set(["O"]);for(let i=0;i<nodes.length;i++)for(let Q of P){let R=F.add(nodes[i],Q),s=key(R);if(!seen.has(s)){seen.add(s);nodes.push(R)}}assert(nodes.length<2*F.p+10,"image");return nodes}
 function witness(A,p){let C=new Set(A[2]);for(let x of A[0])for(let y of A[1]){if(x===0&&y===p||x===p&&y===0)return [x,y,A[2][0]];if(x===0||y===0){if(C.has(p))return [x,y,p];continue}if(x===p||y===p){if(C.has(0))return [x,y,0];continue}let z=1,b=x*y%p,k=p-2;while(k){if(k&1)z=z*b%p;b=b*b%p;k>>=1}if(C.has(z))return [x,y,z]}return null}
 const prime=p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return p>=2};

 const P=[79,107,71,59,193,89,47,251,379,439,179,167,503,409,223],remaining=V.map((_,j)=>j).filter(j=>!residual.excluded.some(e=>e.case===j));
 const ok=(a,p)=>{let v=a.map(x=>x===p?[1,0]:[x,1]);return M(v.reduce((s,x)=>s*x[0],1)-v.reduce((s,x)=>s*x[1],1),p)===0};
 let checked=[];
 for(let e of residual.excluded){let F=gs.map(g=>field(e.p,g)),I=B.map((K,i)=>quotient(K,F[i])),A=I.map((J,i)=>[...new Set(J.nodes.map(n=>F[i].ratio(F[i].add(F[i].lin(V[e.case][i]),n.P))))]);assert(A.every((v,i)=>v.length===e.ratios[i].length&&v.every(x=>e.ratios[i].includes(x))),"residual set");let n=0;for(let a of A[0])for(let b of A[1])for(let c of A[2])if(ok([a,b,c],e.p))n++;assert(n===0,"residual false");checked.push({case:e.case,p:e.p,triples:A.reduce((s,v)=>s*v.length,1)})}
 let records=[],excluded=[];
 for(let k=0;k<P.length;k++){let p=P[k],F=gs.map(g=>field(p,g)),I=B.map((K,i)=>quotient(K,F[i]));
  for(let l=k+1;l<P.length;l++){let q=P[l],G=gs.map(g=>field(q,g)),J=I.map((I,i)=>close(G[i],I.K));
   for(let caseId of remaining){if(excluded.some(e=>e.case===caseId))continue;
    const vs=V[caseId],A=I.map((I,i)=>{let f=F[i],g=G[i],U=f.lin(vs[i]),W=g.lin(vs[i]),T=I.B.map(g.lin);
     return I.nodes.map(e=>{let Q=e.v.reduce((z,c,t)=>g.add(z,g.mul(T[t],c)),W),r=f.ratio(f.add(U,e.P)),S=[...new Set(J[i].map(R=>g.ratio(g.add(Q,R))))];return {r,S}})});
    let tested=0,found=null;
    outer:for(let a of A[0])for(let b of A[1])for(let c of A[2]){if(!ok([a.r,b.r,c.r],p))continue;tested++;let w=witness([a.S,b.S,c.S],q);if(w){assert(ok(w,q),"q witness");found={p:[a.r,b.r,c.r],q:w};break outer}}
    let row={case:caseId,p,q,first_group_sizes:I.map(e=>e.nodes.length),conditional_second_sizes:J.map(e=>e.length),compatible_first_triples_tested:tested,witness:found};records.push(row);if(!found)excluded.push(row);
   }
  }
 }
 return {scope:"Joint full-kernel projection for pairs of residual primes. Full first-image enumeration and conditional second-image closure; exact exclusion when no jointly compatible triple exists.",independent_single_prime_checks:checked,remaining,records,excluded,remaining_after:remaining.filter(j=>!excluded.some(e=>e.case===j))};
}
