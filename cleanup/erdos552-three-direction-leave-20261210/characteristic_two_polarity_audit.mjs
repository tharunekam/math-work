function audit() {
  const results=[];
  for (const [m,poly] of [[2,7],[3,11],[4,19],[5,37],[6,67]]) {
    const Q=1<<m, q=Q-1, n=q*q;
    const assert=(b,s)=>{if(!b)throw new Error(`${m}: ${s}`)};
    function mul(a,b) {let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&Q)a^=poly;}return c;}
    const M=Array.from({length:Q},(_,i)=>Array.from({length:Q},(_,j)=>mul(i,j)));
    const inv=new Int32Array(Q);
    for(let i=1;i<Q;i++){for(let j=1;j<Q;j++)if(M[i][j]===1)inv[i]=j;assert(inv[i]!==0,"field inverse");}
    let exp,log;
    for(let g=2;g<Q;g++){const e=[], l=new Int32Array(Q).fill(-1);let a=1;
      while(l[a]===-1){l[a]=e.length;e.push(a);a=M[a][g];}
      if(e.length===q){exp=e;log=l;break;}}
    assert(exp!==undefined,"primitive generator");
    const id=(x,u)=>(x-1)*q+u-1;
    const coords=i=>[1+Math.floor(i/q),1+i%q];
    const adj=Array.from({length:n},()=>[]);
    let edges=0;
    for(let a=0;a<n;a++){const [x,u]=coords(a);for(let y=1;y<Q;y++){
      if(y===x)continue;const v=M[x^y][inv[u]], b=id(y,v);
      assert(v!==0 && a!==b,"valid neighbor");adj[a].push(b);edges++;
    }assert(adj[a].length===q-1,"degree");}
    for(let a=0;a<n;a++)for(const b of adj[a])assert(adj[b].includes(a),"symmetry");
    const codeg=new Uint8Array(n*n);let wedges=0;
    for(const ns of adj)for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++){
      const a=Math.min(ns[i],ns[j]),b=Math.max(ns[i],ns[j]);assert(codeg[a*n+b]===0,"C4");codeg[a*n+b]=1;wedges++;
    }
    let pairs=0,leaves=0;
    for(let a=0;a<n;a++){const [x,u]=coords(a);for(let b=a+1;b<n;b++){const [y,v]=coords(b);
      const expected=x!==y&&u!==v&&M[x][v]!==M[y][u];
      assert(codeg[a*n+b]===Number(expected),"exact leave");
      pairs++;if(!expected)leaves++;
    }}
    assert(2*leaves===n*3*(q-1),"leave degree");
    const F=Array(q).fill(0);const mod=x=>((x%q)+q)%q;
    for(let i=1;i<q;i++)F[i]=mod(2*log[1^exp[i]]-i);
    const image=(s,t)=>id(M[exp[s]][exp[s]],M[exp[s]][exp[t]]);
    assert(new Set(Array.from({length:n},(_,i)=>image(Math.floor(i/q),i%q))).size===n,"coordinate bijection");
    let isomorphismChecks=0;
    for(let s=0;s<q;s++)for(let t=0;t<q;t++)for(let r=0;r<q;r++){if(s===r)continue;
      const v=mod(F[mod(r-s)]-t);assert(adj[image(s,t)].includes(image(r,v)),"log matching image");isomorphismChecks++;
    }
    results.push({m,Q,q,vertices:n,degree:q-1,edges:edges/2,pairs,wedges,leaves,isomorphismChecks});
  }
  return results;
}
console.log(JSON.stringify(audit(), null, 2));
