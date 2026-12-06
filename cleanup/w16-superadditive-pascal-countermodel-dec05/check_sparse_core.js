// Exact labeled-graph replay of sparse-core incidence and clique exterior bounds.
// All S,T through n=5; all S and T=S, V-S, or singleton through n=6.
// All arithmetic is integer and below 2^53 for these sizes.
function replay() {
  let graphs=0, sets=0, projections=0, positiveExcess=0, cliques=0, assertions=0;
  const check = (b) => { if(!b) throw Error("incidence replay failed"); assertions++; };
  for(let n=1;n<=6;n++){
    const pairs=[]; for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)pairs.push([u,v]);
    const all=(1<<n)-1, pop=Array.from({length:all+1},(_,x)=>x.toString(2).replace(/0/g,"").length);
    const vertices=Array.from({length:all+1},(_,x)=>Array.from({length:n},(_,i)=>i).filter(i=>x&(1<<i)));
    for(let mask=0;mask<(1<<pairs.length);mask++){
      const adj=Array(n).fill(0);
      for(let i=0;i<pairs.length;i++)if(mask&(1<<i)){const [u,v]=pairs[i];adj[u]|=1<<v;adj[v]|=1<<u;}
      const deg=adj.map(x=>pop[x]); graphs++;
      for(let S=1;S<=all;S++){
        const sv=vertices[S],s=sv.length;
        let a=n,D=0,B=0,C=0,cap=0,clique=true;
        for(const u of sv){a=Math.min(a,deg[u]);D=Math.max(D,deg[u]);C+=deg[u];
          for(const v of sv)if(u<v){cap=Math.max(cap,pop[adj[u]&adj[v]]);if(!(adj[u]&(1<<v)))clique=false;}}
        const x=adj.map(x=>pop[x&S]);
        for(const v of x)B+=v*v;
        const V=n*B-C*C, U=n*s*D+n*cap*s*(s-1)-(s*a)**2;
        check(x.reduce((a,b)=>a+b,0)===C);
        check(B===C+sv.reduce((z,u)=>z+sv.reduce((w,v)=>w+(u!==v?pop[adj[u]&adj[v]]:0),0),0));
        check(0<=V && V<=U); sets++;
        const targets=n<=5?vertices.map((_,i)=>i).slice(1):[...new Set([S,all^S,...Array.from({length:n},(_,i)=>1<<i)])].filter(Boolean);
        for(const T of targets){
          const tv=vertices[T],t=tv.length,A=tv.reduce((z,v)=>z+x[v],0);
          check((n*A-t*C)**2<=t*(n-t)*V);
          check(Math.max(0,n*A-t*s*D)**2<=t*(n-t)*U);
          projections++; if(n*A>t*s*D)positiveExcess++;
        }
        if(clique&&s>=2){
          const ext=vertices[all^S],out=ext.reduce((z,v)=>z+x[v],0);
          const out2=ext.reduce((z,v)=>z+x[v]*(x[v]-1),0);
          check(cap>=s-2);
          check(out2<=s*(s-1)*(cap-s+2));
          check(out===C-s*(s-1));
          check(out*out<=(n-s)*(out2+out));
          check(s*Math.max(0,a-s+1)**2<=(n-s)*(D-s+1+(s-1)*(cap-s+2)));
          cliques++;
        }
      }
    }
  }
  return {graphs,sets,projections,positiveExcess,cliques,assertions,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
