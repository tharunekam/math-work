function audit(){
  const assert=(x,msg)=>{if(!x)throw Error(msg)};
  const result={fields:0,graphs:0,vertices:0,edges:0,neighborPairs:0,partialCorrections:0,internalCorrections:0,oddOrders:0,lowerBoundary:0};
  for(const [q,poly] of [[8,11],[16,19],[32,37],[64,67]]){
    function mul(a,b){let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&q)a^=poly;}return c}
    const inv=Array(q).fill(0);for(let a=1;a<q;a++){for(let b=1;b<q;b++)if(mul(a,b)===1){inv[a]=b;break}assert(inv[a]!==0,"field inverse")}
    const pairs=[];for(let a=2;a<q;a++)if(a<inv[a])pairs.push([a,inv[a]]);
    assert(pairs.length===(q-2)/2,"reciprocal pair count");result.fields++;
    const betas=[];for(let x=0;x<q;x++)if(x<(x^1))betas.push([x,x^1]);
    for(let k=4;k<q;k+=2){
      const A=pairs.slice(0,k/2).flat();assert(A.length===k,"base count");
      for(let t=0;t<=q;t++){
        if(q>=32 && !(k===4||k===q-2||k===q/2||k===q/2-2))continue;
        if(q===64 && !(t<=4||t>=q-4||Math.abs(t-q/2)<=1))continue;
        const even=t-(t%2), T=betas.slice(0,even/2).flat();
        const N=k*q+t;const G=Array.from({length:N},()=>new Set());
        const add=(u,v)=>{assert(u!==v&&!G[u].has(v),"add");G[u].add(v);G[v].add(u)};
        const del=(u,v)=>{assert(G[u].delete(v)&&G[v].delete(u),"delete")};
        for(let i=0;i<k;i++){
          const aa=mul(A[i],A[i]);assert(aa!==0,"internal nonzero");
          for(let x=0;x<q;x++)if(x<(x^aa))add(i*q+x,i*q+(x^aa));
          for(let j=i+1;j<k;j++)for(let x=0;x<q;x++)add(i*q+x,j*q+(x^mul(A[i],A[j])));
        }
        for(let z=0;z<T.length;z++)for(let i=0;i<k;i++)add(k*q+z,i*q+T[z]);
        for(let i=0;i<k;i+=2)for(const x of T){del(i*q+x,(i+1)*q+(x^1));result.partialCorrections++;}
        if(t%2){
          const aa=mul(A[0],A[0]);let count=0;
          for(let x=0;x<q&&count<k/2;x++)if(x<(x^aa)){
            del(x,x^aa);add(x,N-1);add(x^aa,N-1);count++;result.internalCorrections++;
          }
          assert(count===k/2,"internal correction size");result.oddOrders++;
        }
        const seen=new Uint8Array(N*N);
        for(let v=0;v<N;v++){assert(G[v].size===k,"degree");const L=[...G[v]];for(let i=0;i<k;i++){assert(G[L[i]].has(v),"symmetry");for(let j=i+1;j<k;j++){
          const a=Math.min(L[i],L[j]),b=Math.max(L[i],L[j]);assert(seen[a*N+b]===0,"four-cycle");seen[a*N+b]=1;result.neighborPairs++;
        }}}
        result.graphs++;result.vertices+=N;result.edges+=N*k/2;if(t===0)result.lowerBoundary++;
      }
    }
  }
  return result;
}
console.log(JSON.stringify(audit(),null,2));
