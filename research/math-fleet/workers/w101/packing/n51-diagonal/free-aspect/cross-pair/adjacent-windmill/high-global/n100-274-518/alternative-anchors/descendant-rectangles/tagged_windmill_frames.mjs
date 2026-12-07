/** Direct four-panel frames of the target square. In cyclic order, the
 * four outer panels are left, bottom, right, top. All other panels may
 * rotate freely. After fixing left/top/right the entire five-region
 * dissection is determined. An outside hole may be rotated to bottom.
 */
export function frameHoles(side, inventory, target, {rawLabels=true, keep=1500,twoHoleTest=null,centred=false,outer=true,requireKnown=null}={}) {
  const full=BigInt('0x'+target);
  const pool=[],byHeight=new Map,byWidth=new Map,byShape=new Map;
  const add=(map,k,e)=>{if(!map.has(k))map.set(k,[]);map.get(k).push(e);};
  for(let i=0;i<inventory.length;i++){
    const [a,b,m]=inventory[i];
    if(BigInt('0x'+m)&~full)throw Error('rectangle outside target inventory');
    for(const [w,h] of a===b?[[a,b]]:[[a,b],[b,a]]){
      const e={i,w,h,m:BigInt('0x'+m)};
      add(byHeight,h,e);add(byWidth,w,e);add(byShape,w+'/'+h,e);pool.push(e);
    }
  }
  const holes=new Map,paired=new Map,stats={topPairs:0,threeOuter:0,centredAdjacent:0,centredOpposite:0,triples:0,formed:0,tooLarge:0,unique:0,paired:0},complete=[];
  const bits=m=>{let n=0;for(let t=m;t;t&=t-1n)n++;return n;};
  function save(kind,w,h,used,regions,shape){
    if(requireKnown && !regions.some(i=>i>=0&&requireKnown(i)))return;
    const rem=full^used;if(!rem)return;
    if(rawLabels){
      const max=rem.toString(2).length;
      if(max>Math.min(w,h)||max+1>Math.max(w,h)){stats.tooLarge++;return;}
    }
    const dim=[Math.min(w,h),Math.max(w,h)],hex=rem.toString(16),key=dim.join('/')+'/'+hex;
    if(holes.has(key))return;
    holes.set(key,{kind,shape,regions,size:dim,remaining:hex,count:bits(rem)});
  }
  function pair(kind,shape,regions,used,one,two){
    if(!twoHoleTest || (requireKnown && !regions.some(i=>i>=0&&requireKnown(i))))return;
    const remaining=full^used,data=twoHoleTest(remaining,one,two);if(!data)return;
    const key=remaining.toString(16)+'/'+[one,two].map(a=>a.slice().sort((x,y)=>x-y).join('/')).sort().join('/');
    if(!paired.has(key))paired.set(key,{kind,shape,regions,sizes:[one,two],remaining:remaining.toString(16),count:bits(remaining),budget:data});
  }
  for(const l of pool)for(const t of byHeight.get(side-l.h)??[]){
    if(t.w<=l.w||(l.m&t.m))continue;
    const c=l.w,g=t.w-c,r=side-t.w;
    if(r<=0)continue;
    const lt=l.m|t.m;stats.topPairs++;
    if(centred)for(const m of byWidth.get(g)??[]){
      if(m.h>=l.h||(m.m & lt))continue;
      const q=m.h,b=l.h-q;stats.centredAdjacent++;
      pair('bottom-and-right',[c,b,g,q],[l.i,-1,-1,t.i,m.i],lt|m.m,[side-c,b],[r,side-b]);
    }
    if(!outer)continue;
    for(const d of byWidth.get(r)??[]){
      const q=d.h-t.h,b=side-d.h;
      if(q<=0||b<=0||(d.m & lt))continue;
      const base=lt|d.m,mid=byShape.get(g+'/'+q)??[],bottom=byShape.get((side-c)+'/'+b)??[];
      stats.threeOuter++;const shape=[c,b,g,q];
      pair('bottom-and-centre',shape,[l.i,-1,d.i,t.i,-1],base,[side-c,b],[g,q]);
      if(!mid.length&&!bottom.length)continue;stats.triples++;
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
  if(centred&&twoHoleTest){
    const shapes=[...byShape.values()].map(entries=>({w:entries[0].w,h:entries[0].h,entries}));
    for(const L of shapes)for(const R of shapes){
      const g=side-L.w-R.w,q=L.h+R.h-side;
      if(g<=0||q<=0||q>=L.h||q>=R.h)continue;
      const mids=byShape.get(g+'/'+q);if(!mids)continue;
      const c=L.w,b=side-R.h;
      for(const l of L.entries)for(const d of R.entries){
        if(l.i>=d.i||(l.m&d.m))continue;
        const lr=l.m|d.m;
        for(const m of mids){
          if(m.m&lr)continue;stats.centredOpposite++;
          pair('bottom-and-top',[c,b,g,q],[l.i,-1,d.i,-1,m.i],lr|m.m,[side-c,b],[c+g,side-L.h]);
        }
      }
    }
  }
  stats.unique=holes.size;stats.paired=paired.size;
  const values=[...holes.values()].sort((a,b)=>a.count-b.count||a.size[0]-b.size[0]||a.size[1]-b.size[1]||a.remaining.localeCompare(b.remaining));
  const second=[...paired.values()].sort((a,b)=>a.count-b.count||a.budget.flexible.length-b.budget.flexible.length);
  return {stats,complete,holes:values.slice(0,keep),paired:second.slice(0,keep),truncated:values.length>keep||second.length>keep};
}
