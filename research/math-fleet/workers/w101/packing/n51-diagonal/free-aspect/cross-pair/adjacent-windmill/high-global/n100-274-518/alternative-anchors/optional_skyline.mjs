/** Exact optional-inventory rectangle packing by a lowest uncovered cell.
 * Pieces that cannot fit the other rectangle are mandatory. All four
 * global corner reflections are equivalent as the output records inventories. */
export function optionalSkyline(size, other, word, {
  limit=50000, solutionLimit=Infinity, onPhysical=()=>false, swapAxes=false
}={}) {
  const axes=size.slice().sort((a,b)=>a-b);if(swapAxes)axes.reverse();
  const [width,height]=axes,[short,long]=other.slice().sort((a,b)=>a-b);
  const labels=[],lookup=new Map;let all=0n;
  for(let m=BigInt('0x'+word);m;m&=m-1n){
    const bit=m&-m,k=bit.toString(2).length;
    const here=k<=Math.min(width,height)&&k+1<=Math.max(width,height);
    const there=k<=short&&k+1<=long;
    if(!here&&!there)return {status:'excluded',reason:'tile-fits-neither',nodes:0,placements:[]};
    if(here){const p={bit,k,area:k*(k+1),required:!there};labels.push(p);lookup.set(bit,p);all|=bit;}
  }
  labels.sort((a,b)=>b.k-a.k);
  const cols=new Uint16Array(width),dead=new Set,found=new Map,trace=[];
  const clipped=(2n<<BigInt(width))-1n, cache=new Map([[0n,1n]]);
  const stats={nodes:0,roots:0,complete:0,xNodes:0,pruned:0,cacheHits:0};
  let capped=false,solved=false,corner=0;
  function reaches(rem){
    if(cache.has(rem))return cache.get(rem);
    const bit=rem&-rem,k=BigInt(lookup.get(bit).k),prev=reaches(rem^bit);
    const next=(prev|(prev<<k)|(prev<<(k+1n)))&clipped;
    if(cache.size<20000)cache.set(rem,next);return next;
  }
  function search(rem,area){
    if(++stats.nodes>limit){capped=true;return;}
    let x=0,y=height;
    for(let i=0;i<width;i++)if(cols[i]<y){y=cols[i];x=i;}
    if(y===height){
      if(labels.some(p=>p.required&&(rem&p.bit)))return;
      stats.complete++;const mask=(all^rem).toString(16);
      if(found.has(mask))return;
      const result={mask,tiles:trace.slice()};found.set(mask,result);solved=Boolean(onPhysical(result));
      if(!solved&&found.size>=solutionLimit)capped=true;
      return;
    }
    const key=rem+'/'+corner+'/'+String.fromCharCode(...cols);
    if(dead.has(key)){stats.cacheHits++;return;}
    let end=x+1;while(end<width&&cols[end]===y)end++;
    const bands=new Int32Array(width+1),gaps=new Set,levels=new Set(cols);
    for(const z of levels)if(z<height){
      let length=0;
      for(let j=0;j<=width;j++){
        if(j<width&&cols[j]<=z){length++;continue;}
        if(length){bands[length]=Math.max(bands[length],height-z);gaps.add(length);length=0;}
      }
    }
    for(let w=width-1;w;w--)bands[w]=Math.max(bands[w],bands[w+1]);
    let can=0n,available=0,required=0;
    for(const p of labels)if(rem&p.bit){
      if((bands[p.k]??0)>=p.k+1||(bands[p.k+1]??0)>=p.k){
        can|=p.bit;available+=p.area;if(p.required)required+=p.area;
      }else if(p.required){stats.pruned++;return;}
    }
    if(available<area||area<required){stats.pruned++;return;}
    const ways=reaches(can);
    for(const gap of gaps)if(!(ways&(1n<<BigInt(gap)))){stats.pruned++;return;}
    const before=stats.complete;
    for(const p of labels)if(can&p.bit){
      for(const w of [p.k,p.k+1]){
        const h=2*p.k+1-w;
        if(w>end-x||y+h>height)continue;
        const first=!trace.length,isCorner=(x===0||x+w===width)&&(y===0||y+h===height);
        if(first&&width===height&&w>h || !first&&isCorner&&p.k>corner)continue;
        if(first){corner=p.k;stats.roots++;}
        cols.fill(y+h,x,x+w);trace.push([p.k,x,y,w,h]);search(rem^p.bit,area-p.area);
        trace.pop();cols.fill(y,x,x+w);if(first)corner=0;
        if(capped||solved)return;
      }
    }
    if(before===stats.complete&&dead.size<30000)dead.add(key);
  }
  search(all,width*height);
  return {status:solved?'witness':capped?'partial':found.size?'enumerated':'excluded',size:axes,
    available:labels.length,mandatory:labels.filter(p=>p.required).length,...stats,placements:[...found.values()]};
}
