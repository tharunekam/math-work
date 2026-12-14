function audit(){
  const counts={baseGraphs:0,liftVertices:0,degreeChecks:0,wedgeChecks:0,baseTriangles:0,liftTriangles:0,completeVertexTriangleChecks:0};
  const assert=(x,m)=>{if(!x)throw Error(m)};
  for(const [Q,poly] of [[4,7],[8,11],[16,19],[32,37],[64,67]]){
    const mul=(a,b)=>{let z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&Q)a^=poly;}return z};
    const inv=Array(Q).fill(0);for(let a=1;a<Q;a++){for(let b=1;b<Q;b++)if(mul(a,b)===1){inv[a]=b;break}assert(inv[a],"nonfield")}
    const run=(labels,edges,complete=false)=>{
      const l=labels.length,q=Q-1,n=l*q,adj=Array.from({length:n},()=>[]),deg=Array(l).fill(0),E=Array.from({length:l},()=>new Uint8Array(l));
      for(const [i,j] of edges){
        E[i][j]=E[j][i]=1;deg[i]++;deg[j]++;
        for(let u=1;u<Q;u++){const v=mul(labels[i]^labels[j],inv[u]);assert(v!==0,"zero matching");
          const a=i*q+u-1,b=j*q+v-1;adj[a].push(b);adj[b].push(a)}
      }
      counts.baseGraphs++;counts.liftVertices+=n;
      let bt=0,lt=0;
      for(let i=0;i<l;i++)for(let j=i+1;j<l;j++)if(E[i][j])for(let k=j+1;k<l;k++)if(E[i][k]&&E[j][k])bt++;
      const seen=new Uint8Array(n*n), trianglesByBase=new Map();
      for(let v=0;v<n;v++){
        const N=adj[v];assert(N.length===deg[Math.floor(v/q)],"degree");counts.degreeChecks++;
        let tv=0;
        for(let i=0;i<N.length;i++)for(let j=i+1;j<N.length;j++){
          const a=Math.min(N[i],N[j]),b=Math.max(N[i],N[j]);
          assert(!seen[a*n+b],"C4");seen[a*n+b]=1;counts.wedgeChecks++;
          if(adj[a].includes(b)){
            tv++;if(v<a){lt++;const key=[Math.floor(v/q),Math.floor(a/q),Math.floor(b/q)].sort((a,b)=>a-b).join(",");
              assert(!trianglesByBase.has(key),"duplicate triangle");trianglesByBase.set(key,1)}
          }
        }
        if(complete){assert(tv===(Q-2)/2,"complete triangle count");counts.completeVertexTriangleChecks++}
      }
      assert(bt===lt,"triangle count");counts.baseTriangles+=bt;counts.liftTriangles+=lt;
    };
    for(let l=1;l<=Math.min(Q,5);l++){
      const pairs=[];for(let i=0;i<l;i++)for(let j=i+1;j<l;j++)pairs.push([i,j]);
      for(let mask=0;mask<2**pairs.length;mask++)run(Array.from({length:l},(_,i)=>i),pairs.filter((_,i)=>mask&(1<<i)));
    }
    const all=Array.from({length:Q},(_,i)=>i),pairs=[];
    for(let i=0;i<Q;i++)for(let j=i+1;j<Q;j++)pairs.push([i,j]);
    run(all,pairs,true);
    // Nonzero-only labels and cyclic regular bases.
    const nz=all.slice(1);
    for(let k=0;k<=Math.min(Q-2,10);k+=2){
      const es=[];for(let i=0;i<nz.length;i++)for(let j=i+1;j<nz.length;j++)if(Math.min(j-i,nz.length-j+i)<=k/2)es.push([i,j]);
      run(nz,es);
    }
  }
  return counts;
}
console.log(JSON.stringify(audit(),null,2));
