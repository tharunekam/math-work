function degreeTests(maxOrder=6) {
  function pop(x) { let k=0; while(x) { x&=x-1; k++; } return k; }
  function graphs(n, callback) {
    const all=(1<<n)-1;
    for(let code=0;code<2**(n*(n-1)/2);code++) {
      const adj=Array(n).fill(0);
      for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(code>>(i*(i-1)/2+j)&1){adj[i]|=1<<j;adj[j]|=1<<i;}
      const red=new Uint8Array(all+1),blue=new Uint8Array(all+1);
      for(let m=1;m<=all;m++){const p=m&-m,v=31-Math.clz32(p),rest=m^p;red[m]=Math.max(red[rest],1+red[rest&adj[v]]);blue[m]=Math.max(blue[rest],1+blue[rest&~adj[v]]);}
      callback(n,all,code,adj,red,blue);
    }
  }
  const avoid=Array.from({length:maxOrder+2},()=>Array(maxOrder+2).fill(-1));
  for(let n=0;n<=maxOrder;n++)graphs(n,(n,all,code,adj,red,blue)=>{
    for(let a=red[all]+1;a<=maxOrder+1;a++)for(let b=blue[all]+1;b<=maxOrder+1;b++)avoid[a][b]=n;
  });
  const result={max_order:maxOrder,graphs:0,instances:0,first_forced:0,second_forced:0,
    first_forced_and_tight_positive:0,second_forced_and_tight_nontrivial:0,first_example:null,second_example:null};
  for(let n=0;n<=maxOrder;n++)graphs(n,(n,all,code,adj,red,blue)=>{
    result.graphs++;
    const k=red[all]+1,l=blue[all]+1;
    for(let v=0;v<n;v++)for(let D=0;D<=Math.max(0,n-2);D++){
      const deg=pop(adj[v]);
      let C=0;
      for(let u=0;u<n;u++)if(adj[v]>>u&1){
        const distance=pop((adj[v]^adj[u])&all&~(1<<v)&~(1<<u));
        if(distance<=D)C|=1<<u;
      }
      for(let s=0;s+2<=k;s++){
        const c=pop(C),a=k-(s+2),nearCap=s*(D+1),residual=Math.max(0,avoid[a][l]);
        // If the residual threshold is not attained by maxOrder, this is a
        // lower bound on R(a,l)-1; verifying the smaller numerical cap suffices.
        const degreeCap=(s+1)*(D+1)+residual;
        const few=c<=nearCap,small=deg<=degreeCap;
        if(!few&&!small)throw Error("dichotomy "+[n,code,v,D,s]);
        if(!few&&red[C]<s+1)throw Error("near clique "+[n,code,v,D,s]);
        result.instances++;
        if(!few)result.second_forced++;
        if(!small)result.first_forced++;
        if(!small&&c===nearCap&&c>0){
          result.first_forced_and_tight_positive++;
          if(s>=1&&D>=1&&a>=1)result.first_example??={n,code,v,D,s,k,l,c,deg,nearCap,degreeCap};
        }
        if(!few&&deg===degreeCap&&degreeCap<n-1){
          result.second_forced_and_tight_nontrivial++;
          if(s>=1&&a>=1)result.second_example??={n,code,v,D,s,k,l,c,deg,nearCap,degreeCap};
        }
      }
    }
  });
  return result;
}
console.log(JSON.stringify(degreeTests(),null,2));
