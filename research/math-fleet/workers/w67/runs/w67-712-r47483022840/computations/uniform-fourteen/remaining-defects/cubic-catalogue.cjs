function cubicCatalogue(n){
  const full=(1<<n)-1, sizes=new Uint8Array(full+1);
  for(let s=1;s<=full;s++)sizes[s]=sizes[s&(s-1)]+1;
  const first=s=>31-Math.clz32(s&-s);
  function partition(g){
    let cols=g.map((row,i)=>{
      let reached=1<<i,cur=reached,key=[],t=0;
      for(let k=0;k<n&&cur;k++){let next=0;for(let m=cur;m;m&=m-1)next|=g[first(m)];
        next&=~reached;key.push(sizes[cur]);reached|=next;cur=next;}
      for(let m=row;m;m&=m-1)t+=sizes[row&g[first(m)]];
      return sizes[row]+'-'+t+'-'+key.join('.');
    });
    let keys=[...new Set(cols)].sort();let tag=keys.join(';');
    cols=cols.map(k=>keys.indexOf(k));
    for(;;){const oldN=keys.length;
      const r=g.map((row,i)=>{let ns=[];for(let m=row;m;m&=m-1)ns.push(cols[first(m)]);return cols[i]+'_'+ns.sort((a,b)=>a-b).join('.');});
      keys=[...new Set(r)].sort();const dist=keys.map(()=>0);
      cols=r.map(k=>{const v=keys.indexOf(k);dist[v]++;return v;});tag+='/'+keys.join(';')+'='+dist.join('.');
      if(keys.length===oldN)break;
    }
    return {tag,cols};
  }
  function isomorphic(g,p,h,q){
    const map=Array(n).fill(-1),by=q.map((_,i)=>q.reduce((s,v,j)=>s+(v===p[i]?1<<j:0),0));
    function go(used,count){
      if(count===n)return true;let best=-1,opts=0,small=n+1;
      for(let i=0;i<n;i++)if(map[i]<0){let mask=by[i]&~used;for(let j=0;j<n&&mask;j++)if(map[j]>=0)
        mask&=(g[i]>>j&1)?h[map[j]]:(full^h[map[j]]);
        const m=sizes[mask];if(!m)return false;if(m<small){small=m;best=i;opts=mask;}}
      for(let m=opts;m;m&=m-1){const v=first(m);map[best]=v;
        if(go(used|1<<v,count+1))return true;map[best]=-1;}
      return false;
    }return go(0,0);
  }
  let tried=0,distinct=0,comparisons=0;const seen=new Map(),done=[];
  function rec(g){
    tried++;const p=partition(g),bucket=seen.get(p.tag)||[];
    for(const s of bucket){comparisons++;if(isomorphic(g,p.cols,s.g,s.cols))return;}
    bucket.push({g:g.slice(),cols:p.cols});seen.set(p.tag,bucket);distinct++;
    let a=-1,d=-1;for(let i=0;i<n;i++){const degree=sizes[g[i]];if(degree<3&&degree>d){d=degree;a=i;}}
    if(a<0){done.push(g.slice());return;}
    let candidates=full&~((1<<a)|g[a]);for(let i=0;i<n;i++)if(sizes[g[i]]>=3)candidates&=~(1<<i);
    function add(s,left,chosen){
      if(!left){g[a]|=chosen;for(let m=chosen;m;m&=m-1)g[first(m)]|=1<<a;
        rec(g);
        for(let m=chosen;m;m&=m-1)g[first(m)]^=1<<a;g[a]^=chosen;return;}
      for(let m=s;sizes[m]>=left;m&=m-1){const bit=m&-m;add(m^bit,left-1,chosen|bit);}
    }add(candidates,3-d,0);
  }rec(Array(n).fill(0));
  return {n,tried,distinct,comparisons,count:done.length,graphs:done};
}
if(require.main===module)console.log(JSON.stringify(cubicCatalogue(Number(process.argv[2]||14))));
module.exports={cubicCatalogue};
