function check(){
  const comb=(n,k)=>{let a=[];function rec(x,i){if(x.length===k){a.push(x);return}for(let j=i;j<n;j++)rec([...x,j],j+1)}rec([],0);return a};
  function families(k,t){let out=[];function rec(xs,n){if(xs.length===t){out.push(xs);return}for(const a of comb(n+k,k)){const fresh=a.filter(i=>i>=n);if(fresh.some((x,i)=>x!==n+i))continue;rec([...xs,a],n+fresh.length)}}rec([],0);return out}
  const stats={};
  for(const t of [2,3]){
    const z=stats[t]={families:0,scalar:0,smallIndex:0,endpointCapacity:0,forcedRows:0,forcedEndpoints:0,kernel:0,unresolved:0};
    for(const ts of families(3,t))for(const es of families(2,t)){
      if(new Set(ts.map((x,i)=>x+'|'+es[i])).size!==t)continue;
      z.families++;
      const C=new Map(),P=new Set(),V=new Set();
      for(let i=0;i<t;i++)for(const ix of comb(3,2)){
        let p=ix.map(j=>ts[i][j]),e=es[i],key=p+'|'+e;
        let c=C.get(key)||{p,e,m:0};c.m++;C.set(key,c);
        for(const x of e){P.add(p+'|'+x);for(const j of p)V.add(j+'|'+x)}
      }
      const B=C.size,U=14-t,S=17-B;
      if(B<3+t||B>Math.min(3*t,9))continue;z.scalar++;
      if(new Set(ts.flat()).size<4){z.smallIndex++;continue}
      if(V.size<S){z.endpointCapacity++;continue}
      let req=new Set(),opts=[];
      for(const c of C.values()){let a=c.e.map(x=>c.p+'|'+x);if(c.m===1)a.forEach(x=>req.add(x));else if(c.m===2)opts.push(a)}
      let min=Infinity;
      function rec(i,R){if(i===opts.length){min=Math.min(min,R.size);return}for(const x of opts[i])rec(i+1,new Set([...R,x]))}
      rec(0,req);
      if(min>U){z.forcedRows++;continue}
      if(t===2&&B===6&&req.size===U){
        if(V.size!==S){z.forcedEndpoints++;continue}
        const J=ts[0].filter(x=>ts[1].includes(x)),E=es[0].filter(x=>es[1].includes(x));
        if(J.length!==1||E.length!==1||P.size!==U)throw Error('bad kernel classification');
        for(const r of req){let [p,x]=r.split('|');let count=[...C.values()].filter(c=>c.p.join(',')===p&&c.e.includes(Number(x))).length;if(count!==1)throw Error('row not unique')}
        z.kernel++;continue;
      }
      z.unresolved++;
    }
    if(z.unresolved)throw Error(JSON.stringify(z));
  }
  return stats;
}
console.log(JSON.stringify(check(),null,2));
