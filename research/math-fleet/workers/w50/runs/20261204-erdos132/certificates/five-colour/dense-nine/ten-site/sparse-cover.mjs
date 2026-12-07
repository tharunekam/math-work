function sparseCover(n,edgeLimit) {
  const permute=(items,fn)=>{function loop(k){if(k===items.length){fn(items);return}for(let i=k;i<items.length;i++){[items[k],items[i]]=[items[i],items[k]];loop(k+1);[items[k],items[i]]=[items[i],items[k]]}}loop(0)};
  const index=(k,i,j)=>{if(j<i)[i,j]=[j,i];return i*(2*k-i-1)/2+j-i-1};
  const unpack=(k,w)=>{const e=[];for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)if(w[index(k,i,j)]==='1')e.push([i,j]);return e};
  function normalize(k,edges){
    const adj=Array(k).fill(0),degree=Array(k).fill(0);
    for(const [u,v] of edges){adj[u]|=1<<v;adj[v]|=1<<u;degree[u]++;degree[v]++;}
    let cls=degree;
    for(let j=0;j<k;j++){
      const sign=Array.from({length:k},(_,i)=>[cls[i],...Array.from({length:k},(_,v)=>v).filter(v=>adj[i]>>v&1).map(v=>cls[v]).sort((a,b)=>a-b)].join(','));
      const ranks=[...new Set(sign)].sort(),nxt=sign.map(s=>ranks.indexOf(s));
      if(cls.every((c,i)=>nxt[i]===c))break;cls=nxt;
    }
    const groups=[];for(let i=0;i<k;i++)(groups[cls[i]]??=[]).push(i);
    let best=null;
    function walk(t,order){
      if(t<groups.length){permute([...groups[t]],p=>walk(t+1,order.concat(p)));return;}
      let w='';for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)w+=(adj[order[i]]>>order[j])&1;
      if(best===null||w<best)best=w;
    }
    walk(0,[]);return best;
  }
  const levels=[[{n:1,w:'',e:0,alpha:1}]];
  for(let s=1;s<=edgeLimit;s++){
    const add=new Map;
    function put(k,edges){
      const w=normalize(k,edges),key=k+'/'+w;if(add.has(key))return;
      const es=unpack(k,w);let alpha=0;
      for(let mask=1;mask<1<<k;mask++){
        if(es.some(([i,j])=>(mask>>i&1)&&(mask>>j&1)))continue;
        let z=mask,c=0;while(z){z&=z-1;c++}alpha=Math.max(alpha,c);
      }
      add.set(key,{n:k,w,e:s,alpha});
    }
    for(const a of levels[s-1]){
      const k=a.n,old=unpack(k,a.w);
      if(k<n)for(let u=0;u<k;u++)put(k+1,old.concat([[u,k]]));
      for(let u=0;u<k;u++)for(let v=u+1;v<k;v++)if(a.w[index(k,u,v)]==='0')put(k,old.concat([[u,v]]));
    }
    levels.push([...add.values()]);
  }
  const parts=levels.slice(1).flat().sort((x,y)=>x.e-y.e||x.n-y.n||x.w.localeCompare(y.w));
  const classes=[];
  function build(k,m,i,chosen,alpha){
    const final=alpha+n-k;
    if(final<=5)classes.push({edges:m,alpha:final,isolated:n-k,components:chosen.map(v=>({sites:v.n,edges:v.e,code:v.w,independence:v.alpha}))});
    for(let j=i;j<parts.length;j++){const a=parts[j];if(m+a.e>edgeLimit)break;if(k+a.n>n)continue;build(k+a.n,m+a.e,j,chosen.concat([a]),alpha+a.alpha);}
  }
  build(0,0,0,[],0);
  return {n,counts_of_connected_types:levels.map(x=>x.length),classes};
}

const catalogue=sparseCover(10,7);
console.log(JSON.stringify(catalogue,null,2));
