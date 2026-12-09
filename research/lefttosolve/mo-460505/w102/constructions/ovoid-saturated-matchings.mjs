function verify(){
  const pow=[1,3,9,27];
  function combine(a,b,k){let z=0;for(const p of pow)z+=p*((Math.floor(a/p)%3+k*(Math.floor(b/p)%3))%3);return z;}
  function norm(a){if(!a)throw Error("zero");return Math.min(a,combine(0,a,2));}
  function sec(a,b){return [norm(combine(a,b,1)),norm(combine(a,b,2))];}
  const P=Array.from({length:80},(_,i)=>i+1).filter(x=>norm(x)===x), axes=pow;
  const C=[];
  function caps(A,start){if(A.length===10){C.push(A);return;}for(let i=start;i<P.length;i++){let x=P[i];if(A.includes(x))continue;if(A.some((a,j)=>A.slice(j+1).some(b=>sec(a,b).includes(x))))continue;caps([...A,x],i+1);}}
  caps(axes,0);
  const results=[];
  for(const A of C){
    const N=P.filter(x=>!A.includes(x)), E=[], by=N.map(()=>[]);
    for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){const ends=sec(A[i],A[j]).map(x=>N.indexOf(x));if(ends.some(x=>x<0)||ends[0]===ends[1])throw Error("bad cap");const e={i,j,m:(1<<ends[0])|(1<<ends[1])};E.push(e);for(const k of ends)by[k].push(e);}
    const hist={prism:0,mobius:0};let nodes=0;
    function classify(es){
      const adj=Array.from({length:10},()=>new Set()), id=(i,j)=>Math.min(i,j)*10+Math.max(i,j), sq=new Map(es.map(({i,j})=>[id(i,j),0]));for(const {i,j} of es){adj[i].add(j);adj[j].add(i);}
      if(adj.some(s=>s.size!==3))throw Error("not cubic");
      let four=0;
      for(let a=0;a<10;a++)for(const b of adj[a])if(b>a)for(const c of adj[b])if(c>a&&c!==b)for(const d of adj[c])if(d>b&&d!==c&&adj[d].has(a)){
        four++;for(const [u,v] of [[a,b],[b,c],[c,d],[d,a]])sq.set(id(u,v),sq.get(id(u,v))+1);
      }
      if(four!==5)throw Error("square count");
      const rung=es.filter(({i,j})=>sq.get(id(i,j))===2), rims=es.filter(({i,j})=>sq.get(id(i,j))===1);
      if(rung.length!==5||rims.length!==10||new Set(rung.flatMap(({i,j})=>[i,j])).size!==10)throw Error("rungs");
      const R=Array.from({length:10},()=>[]);for(const {i,j} of rims){R[i].push(j);R[j].push(i);}
      if(R.some(r=>r.length!==2))throw Error("rim degree");
      const seen=new Set(), cycles=[];
      for(let v=0;v<10;v++)if(!seen.has(v)){let cyc=[],p=-1,x=v;while(!seen.has(x)){seen.add(x);cyc.push(x);const y=R[x].find(y=>y!==p);p=x;x=y;}if(x!==v)throw Error("rim cycle");cycles.push(cyc);}
      if(cycles.length===1&&cycles[0].length===10){const c=cycles[0];if(rung.some(({i,j})=>Math.abs(c.indexOf(i)-c.indexOf(j))!==5))throw Error("wrong Mobius");hist.mobius++;}
      else if(cycles.length===2&&cycles.every(c=>c.length===5)){const [c,d]=cycles,other=new Map();for(const {i,j} of rung){other.set(i,j);other.set(j,i);}if(c.some((x,k)=>!R[other.get(x)].includes(other.get(c[(k+1)%5])))||c.some(x=>!d.includes(other.get(x))))throw Error("wrong prism");hist.prism++;}
      else throw Error("unknown graph");
    }
    function dfs(m,es){nodes++;if(m===0){classify(es);return;}const k=31-Math.clz32(m&-m);for(const e of by[k])if((e.m&m)===e.m)dfs(m^e.m,[...es,e]);}
    dfs((1<<30)-1,[]);results.push({cap:A, ...hist,nodes});
  }
  if(results.length!==24||results.some(r=>r.prism!==144||r.mobius!==144))throw Error("unexpected census");
  return {normalized_caps:C.length, totals:{prism:3456,mobius:3456},results};
}
console.log(JSON.stringify(verify(),null,2));
