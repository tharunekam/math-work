/** Direct four-panel frames of the target square. In cyclic order, the
 * four outer panels are left, bottom, right, top. All other panels may
 * rotate freely. After fixing left/top/right the entire five-region
 * dissection is determined. An outside hole may be rotated to bottom.
 */
export function frameHoles(side, inventory, target, {rawLabels=true, keep=1500}={}) {
  const pool=[],byHeight=new Map,byWidth=new Map,byShape=new Map;
  const add=(map,k,e)=>{if(!map.has(k))map.set(k,[]);map.get(k).push(e);};
  for(let i=0;i<inventory.length;i++){
    const [a,b,m]=inventory[i];
    for(const [w,h] of a===b?[[a,b]]:[[a,b],[b,a]]){
      const e={i,w,h,m:BigInt('0x'+m)};
      add(byHeight,h,e);add(byWidth,w,e);add(byShape,w+'/'+h,e);pool.push(e);
    }
  }
  const full=BigInt('0x'+target),holes=new Map,stats={topPairs:0,triples:0,formed:0,tooLarge:0,unique:0},complete=[];
  const bits=m=>{let n=0;for(let t=m;t;t&=t-1n)n++;return n;};
  function save(kind,w,h,used,regions,shape){
    const rem=full^used;if(!rem)return;
    if(rawLabels){
      const max=rem.toString(2).length;
      if(max>Math.min(w,h)||max+1>Math.max(w,h)){stats.tooLarge++;return;}
    }
    const dim=[Math.min(w,h),Math.max(w,h)],hex=rem.toString(16),key=dim.join('/')+'/'+hex;
    if(holes.has(key))return;
    holes.set(key,{kind,shape,regions,size:dim,remaining:hex,count:bits(rem)});
  }
  for(const l of pool)for(const t of byHeight.get(side-l.h)??[]){
    if(t.w<=l.w||(l.m&t.m))continue;
    const c=l.w,g=t.w-c,r=side-t.w;
    if(r<=0)continue;
    const lt=l.m|t.m;stats.topPairs++;
    for(const d of byWidth.get(r)??[]){
      const q=d.h-t.h,b=side-d.h;
      if(q<=0||b<=0||d.m&lt)continue;
      const base=lt|d.m,mid=byShape.get(g+'/'+q)??[],bottom=byShape.get((side-c)+'/'+b)??[];
      if(!mid.length&&!bottom.length)continue;stats.triples++;
      const shape=[c,b,g,q],core=[l.i,-1,d.i,t.i,-1];
      for(const m of mid){
        if(m.m&base)continue;stats.formed++;
        save('bottom',side-c,b,base|m.m,[l.i,-1,d.i,t.i,m.i],shape);
        for(const v of bottom){
          if((base|m.m)&v.m)continue;
          if((base|m.m|v.m)===full)complete.push({shape,regions:[l.i,v.i,d.i,t.i,m.i]});
        }
      }
      for(const v of bottom){
        if(v.m&base)continue;stats.formed++;
        save('centre',g,q,base|v.m,[l.i,v.i,d.i,t.i,-1],shape);
      }
    }
  }
  stats.unique=holes.size;
  const values=[...holes.values()].sort((a,b)=>a.count-b.count||a.size[0]-b.size[0]||a.size[1]-b.size[1]||a.remaining.localeCompare(b.remaining));
  return {stats,complete,holes:values.slice(0,keep),truncated:values.length>keep};
}
