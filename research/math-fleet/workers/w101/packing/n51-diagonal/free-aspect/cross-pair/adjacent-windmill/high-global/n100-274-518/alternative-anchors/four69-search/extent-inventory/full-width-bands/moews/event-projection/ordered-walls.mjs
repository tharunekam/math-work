// Exact placements in the region between two fully ordered, nonspanning walls.
export function fixedWalls(input,left,right,limit,subsetCache=new Map(),checkCuts=true) {
  const {width,height,labels}=input,n=labels.length;
  const flag=labels.map((_,i)=>1n<<BigInt(i));
  const dx=labels.flatMap(k=>[k,k+1]),dy=labels.flatMap(k=>[k+1,k]);
  const chosen=[],columns=[],stops=[];
  let pool=(1n<<BigInt(n))-1n;
  function wall(order,west){
    let y=0;const line=west?columns:stops;
    for(const c of order){
      const i=c>>1;
      if(!(pool&flag[i])||dx[c]>=width)throw Error("Walls require distinct non-spanning tiles");
      pool&=~flag[i];const x=west?0:width-dx[c];
      line.push([y,y+dy[c],west?dx[c]:x]);chosen.push([labels[i],x,y,dx[c],dy[c]]);y+=dy[c];
    }
    if(y!==height)throw Error("Wall height mismatch");
  }
  wall(left,true);wall(right,false);
  const cuts=[...new Set([...columns,...stops].map(row=>row[0]).concat(height))].sort((a,b)=>a-b);
  function add(profile,lo,hi,h) {
    if(!h)return;
    const end=profile.at(-1);
    if(end&&end[0]===lo&&end[1]===hi)end[2]+=h;
    else profile.push([lo,hi,h]);
  }
  const initial=[];
  for(let i=0;i<cuts.length-1;i++){
    const y=cuts[i],lo=columns.find(r=>r[0]<=y&&y<r[1])[2],hi=stops.find(r=>r[0]<=y&&y<r[1])[2];
    if(lo>hi)return{status:"excluded",nodes:0,tiles:null};
    add(initial,lo,hi,cuts[i+1]-y);
  }
  const cache=subsetCache,keep=(1n<<BigInt(Math.max(width,height)+1))-1n;
  function attainable(mask){
    const old=cache.get(mask);if(old!==undefined)return old;
    let a=1n;for(let i=0;i<n;i++)if(mask&flag[i]){const b=a<<BigInt(labels[i]);a=(a|b|(b<<1n))&keep}
    if(cache.size<12000)cache.set(mask,a);return a;
  }
  let nodes=0,stopped=false,witness=null;
  function search(profile,avail){
    if(!avail){if(profile.every(([lo,hi])=>lo===hi)){witness=chosen.map(r=>r.slice());return true}return false}
    if(nodes>=limit){stopped=true;return true}
    nodes++;
    const sums=attainable(avail),possible=k=>((sums>>BigInt(k))&1n)!==0n;
    let west=width,east=0;
    const starts=[];let y=0;
    for(const [lo,hi,h] of profile){
      starts.push(y);y+=h;
      if(!possible(hi-lo))return false;
      if(lo<hi){west=Math.min(west,lo);east=Math.max(east,hi)}
    }
    if(west===width)return false;
    if (checkCuts) {
      const cutPositions=new Set();
      let largest=n-1;while(largest>=0&&!(avail&flag[largest]))largest--;
      const side=labels[largest];
      let largeFits=false;
      for(let j=0;j<profile.length;j++){
        const [lo,hi]=profile[j];
        if(lo<hi){cutPositions.add(lo);if(hi<width)cutPositions.add(hi)}
        if(largeFits)continue;
        let commonLeft=lo,commonRight=hi,runHeight=0;
        for(let t=j;t<profile.length;t++){
          commonLeft=Math.max(commonLeft,profile[t][0]);commonRight=Math.min(commonRight,profile[t][1]);
          if(commonRight-commonLeft<side)break;
          runHeight+=profile[t][2];
          if(runHeight>=side+1||runHeight>=side&&commonRight-commonLeft>=side+1){largeFits=true;break}
        }
      }
      if(!largeFits)return false;
      for(const x of cutPositions){
        let gap=0,unions=1n;
        for(const [lo,hi,h] of profile){
          if(lo<=x&&x<hi){gap+=h;continue}
          if(gap){unions|=unions<<BigInt(gap);gap=0}
        }
        if(gap)unions|=unions<<BigInt(gap);
        if(unions&~sums)return false;
      }
    }
    let best=null;
    for(const forward of [true,false]){
      const x=forward?west:east;
      for(let j=0;j<profile.length;){
        const open=t=>t<profile.length&&profile[t][0]<profile[t][1]&&profile[t][forward?0:1]===x;
        if(!open(j)){j++;continue}
        let t=j+1;while(open(t))t++;
        const low=starts[j],high=t===starts.length?height:starts[t],rise=high-low;
        if(!possible(rise))return false;
        for(const up of [true,false]){
          const options=[];
          for(let i=n-1;i>=0;i--)if(avail&flag[i])for(const c of [2*i,2*i+1]){
            const h=dy[c];if(h>rise)continue;
            const nextSums=attainable(avail&~flag[i]);
            if(!((nextSums>>BigInt(rise-h))&1n))continue;
            const y0=up?low:high-h,y1=y0+h;
            let fits=true;for(let k=j;k<t;k++)if(starts[k]<y1&&starts[k]+profile[k][2]>y0&&(profile[k][1]-profile[k][0]<dx[c]||!((nextSums>>BigInt(profile[k][1]-profile[k][0]-dx[c]))&1n))){fits=false;break}
            if(fits)options.push([c,y0]);
          }
          if(!options.length)return false;
          if(!best||options.length<best.options.length)best={forward,x,options};
        }
        j=t;
      }
    }
    for(const [c,y0] of best.options){
      const y1=y0+dy[c],next=[],remaining=avail&~flag[c>>1];
      for(let j=0;j<profile.length;j++){
        const [lo,hi,h]=profile[j],a=starts[j],b=a+h;
        if(b<=y0||a>=y1){add(next,lo,hi,h);continue}
        const mid=Math.max(a,y0),end=Math.min(b,y1);
        add(next,lo,hi,mid-a);
        add(next,best.forward?lo+dx[c]:lo,best.forward?hi:hi-dx[c],end-mid);
        add(next,lo,hi,b-end);
      }
      chosen.push([labels[c>>1],best.forward?best.x:best.x-dx[c],y0,dx[c],dy[c]]);
      if(search(next,remaining))return true;
      chosen.pop();
    }
    return false;
  }
  search(initial,pool);
  return{status:witness?"realized":stopped?"deferred":"excluded",nodes,tiles:witness};
}
