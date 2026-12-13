function run(){
 const P=[17,29,37,41,53,61,73,89],U=[[1,0],[0,1],[-1,0],[0,-1]],alph={line:[[0,0],[1,0],[2,0]],triangle:[[0,0],[1,0],[0,1]]};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],N=([a,b])=>a*a+b*b,sub=([a,b],[c,d])=>[a-c,b-d],conj=([a,b])=>[a,-b];
 function primeRep(p){for(let x=1;x*x<p;x++){const y=Math.floor(Math.sqrt(p-x*x));if(x*x+y*y===p)return [x,y]}throw Error("split")}
 function combos(a,k,i=0,p=[]){if(k===0)return [p];let out=[];for(let j=i;j<=a.length-k;j++)out.push(...combos(a,k-1,j+1,p.concat(a[j])));return out}
 function phases(k){const a=[];for(let x=0;x<4**(k-1);x++){const v=[0];let q=x;for(let j=1;j<k;j++){v.push(q%4);q=Math.floor(q/4)}a.push(v)}return a}
 function words(C,b){let out=[[],[]];function visit(a,parity){if(a.length===2*b){out[parity].push(a);return}for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)visit(a.concat([C[i],C[j]]),parity^Number((j-i+3)%3===2))}visit([],0);return out}
 function signature(a,b){const d=a.map((v,j)=>sub(v,b[j]));const s=[d.reduce((r,v)=>r+N(v),0)];for(let j=0;j<d.length;j++)for(let k=0;k<j;k++)s.push(...mul(d[j],conj(d[k])));return s.join(",")}
 function formalStats(W){const A=W[0],B=W[1],S=new Set(),rows=A.map(()=>new Set()),cols=B.map(()=>new Set());for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){let s=signature(A[i],B[j]);S.add(s);rows[i].add(s);cols[j].add(s)}return {K:S.size,A:rows.map(s=>s.size),B:cols.map(s=>s.size)}}
 function weights(ps){let g=ps.map(primeRep);return g.map((a,i)=>g.reduce((r,v,j)=>mul(r,i===j?conj(v):v),[1,0]))}
 function points(W,ws,phase){const q=ws.map((w,j)=>mul(w,U[phase[j]]));return W.map(L=>L.map(v=>{let x=0,y=0;for(let j=0;j<v.length;j++){const [a,b]=mul(v[j],q[j]);x+=a;y+=b}return [x,y]}))}
 const out=[];
 for(const [alphabet,C] of Object.entries(alph))for(const b of [2,3]){
  const W=words(C,b),F=formalStats(W),n=W[0].length,pools=b===2?combos(P,4):[P.slice(0,6)];let hist={},cnt=0,edges=0,pinCases=0,pinA=0,pinB=0,maxExtra=0,first=null;
  for(const ps of pools){const base=weights(ps);const PP=N(base[0]);if(!Number.isSafeInteger(64*b*b*PP))throw Error("unsafe height");for(const phase of phases(2*b)){
   const [A,B]=points(W,base,phase),S=new Set();for(const [x,y] of A)for(const [u,v] of B)S.add((x-u)**2+(y-v)**2);
   const K=S.size;hist[K]=(hist[K]||0)+1;cnt++;edges+=n*n;if(K>F.K)throw Error("formal failure");
   if(K<F.K){const rr=A.map(()=>new Set()),cc=B.map(()=>new Set());for(let i=0;i<n;i++)for(let j=0;j<n;j++){const d=N(sub(A[i],B[j]));rr[i].add(d);cc[j].add(d)}const a=rr.map((s,i)=>F.A[i]-s.size),c=cc.map((s,i)=>F.B[i]-s.size);if(a.some(x=>x<0)||c.some(x=>x<0))throw Error("pin failure");const aa=a.filter(x=>x>0).length,bb=c.filter(x=>x>0).length;if(aa+bb>0){pinCases++;pinA+=aa;pinB+=bb;maxExtra=Math.max(maxExtra,...a,...c);if(first===null)first={primes:ps,phase,K,A:aa,B:bb,max:Math.max(...a,...c)}}}
  }}
  out.push({alphabet,b,generic:F.K,cases:cnt,edges,histogram:Object.entries(hist).map(([k,v])=>[Number(k),v]),pinCases,pinA,pinB,maxExtra,first})
 }
 return out
}
console.log(JSON.stringify(run()));
