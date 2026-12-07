/** Build a finite dictionary from integral near-packings in a common square. */
export function posesFromLayouts(sources,side,radius,nearSizes=0,dihedral=true) {
  const seen=new Map(),labels=sources[0].map(t=>t[0]).sort((a,b)=>a-b);
  function add(k,x,y,w,h) {
    if(x<0||y<0||x+w>side||y+h>side)return;
    const key=[k,x,y,w].join(",");
    if(!seen.has(key))seen.set(key,{k,x,y,width:w,height:h});
  }
  for(const tiles of sources)for(const [j,X,Y,W,H] of tiles)for(const k of labels){
    if(Math.abs(j-k)>nearSizes)continue;
    for(const w of (j===k?[W]:[k,k+1])){
      const h=2*k+1-w,offsetX=new Set([X,X+W-w]),offsetY=new Set([Y,Y+H-h]);
      for(let x of offsetX)for(let y of offsetY)for(let dx=-radius;dx<=radius;dx++)
        for(let dy=-radius;dy<=radius;dy++){
          const a=x+dx,b=y+dy;
          for(let mode=0;mode<(dihedral?8:1);mode++){
            let u=a,v=b,p=w,q=h;
            if(mode&1){[u,v]=[v,u];[p,q]=[q,p];}
            if(mode&2)u=side-u-p;if(mode&4)v=side-v-q;
            add(k,u,v,p,q);
          }
        }
    }
  }
  return [...seen.values()];
}
