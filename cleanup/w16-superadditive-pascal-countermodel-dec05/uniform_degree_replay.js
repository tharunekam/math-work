function replay() {
  let graphs=0, quantileCases=0, crossCases=0, rowCases=0, assertions=0;
  function check(x){assertions++;if(!x)throw Error("failed at graph "+graphs)}
  for(let n=2;n<=6;n++){
    const edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
    for(let mask=0;mask<2**edges.length;mask++){
      const g=Array.from({length:n},()=>Array(n).fill(0));
      edges.forEach(([i,j],k)=>g[i][j]=g[j][i]=(mask>>k)&1);
      const V=Array.from({length:n},(_,i)=>i);
      let A=V.filter(i=>2*g[i].reduce((a,b)=>a+b,0)<=n-1), B=V.filter(i=>!A.includes(i));
      if(A.length<B.length){[A,B]=[B,A];for(const i of V)for(const j of V)if(i!==j)g[i][j]=1-g[i][j]}
      const M=A.length,L=B.length;
      const sum=a=>a.reduce((x,y)=>x+y,0);
      const r=(i,j,U)=>sum(U.map(k=>g[i][k]*g[j][k]));
      const b=(i,j)=>sum(V.filter(k=>k!==i&&k!==j).map(k=>(1-g[i][k])*(1-g[j][k])));
      let p=2;
      for(const i of A)for(const j of A)if(i!==j)p=Math.max(p,r(i,j,V));
      for(const i of V)for(const j of V)if(i!==j)p=Math.max(p,1+Math.min(r(i,j,V),b(i,j)));
      const d=A.map(i=>sum(A.map(j=>g[i][j]))), D=Math.max(...d);
      const x=B.map(v=>sum(A.map(u=>1-g[v][u]))), X=Math.max(0,...x);
      graphs++;
      for(const v of B){
        const Z=A.filter(u=>!g[v][u]), U=A.filter(u=>g[v][u]), q=A.filter(u=>r(u,v,U)<p).length;
        check((M-q)*(Z.length-p)<=Z.length*D);
        crossCases++;
      }
      for(let K=0;K<M;K++){
        const t=[...d].sort((a,b)=>a-b)[K];
        check(d.filter(v=>v<t).length<=K);
        quantileCases++;
        if(t<1)continue;
        for(let i=0;i<M;i++){
          const u=A[i],m=sum(B.map(v=>1-g[u][v]));
          check((d[i]-K)*(t-1)+(L-m)*(M-1-X)<=p*(M-1));
          rowCases++;
        }
      }
    }
  }
  return {graphs,quantileCases,crossCases,rowCases,assertions};
}
console.log(JSON.stringify(replay()));
