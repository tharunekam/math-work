export const pack = (side, labels, random, settings, pairChance=0.8) => {
  const unused = new Set(labels), macros = [];
  const order = labels.map(k => [k, random()]).sort((a,b) => a[1]-b[1]).map(x=>x[0]);
  for (const k of order) {
    if (!unused.has(k)) continue;
    const next = unused.has(k+1) ? k+1 : unused.has(k-1) ? k-1 : null;
    if (next !== null && random() < pairChance) {
      const low = Math.min(k,next), width = low+1;
      macros.push({w:width,h:2*width,tiles:[[low,0,0,width,low],[low+1,0,low,width,low+2]]});
      unused.delete(k); unused.delete(next);
    } else {
      macros.push({w:k,h:k+1,tiles:[[k,0,0,k,k+1]]}); unused.delete(k);
    }
  }
  for (const macro of macros) macro.priority = Math.max(macro.w,macro.h) + settings.noise*(random()-0.5);
  macros.sort((a,b) => b.priority-a.priority);
  let free=[[0,0,side,side]], placed=[], missing=[], recipes=[];
  function occupy(x,y,w,h) {
    const next=[],X=x+w,Y=y+h;
    for (const [u,v,a,b] of free) {
      const U=u+a,V=v+b;
      if(u>=X||v>=Y||U<=x||V<=y){next.push([u,v,a,b]);continue;}
      if(u<x)next.push([u,v,x-u,b]);if(v<y)next.push([u,v,a,y-v]);
      if(U>X)next.push([X,v,U-X,b]);if(V>Y)next.push([u,Y,a,V-Y]);
    }
    free=next.filter(([u,v,a,b],i)=>!next.some(([U,V,A,B],j)=>i!==j&&U<=u&&V<=v&&U+A>=u+a&&V+B>=v+b&&(U!==u||V!==v||A!==a||B!==b||j<i)));
  }
  for (const macro of macros) {
    let best=Infinity,pose=null;
    for(const [u,v,a,b]of free)for(let rot=0;rot<2;rot++){
      const w=rot?macro.h:macro.w,h=rot?macro.w:macro.h;
      if(w>a||h>b)continue;
      for(let j=0;j<4;j++){
        const x=j&1?u+a-w:u,y=j&2?v+b-h:v,dx=a-w,dy=b-h;
        let cost=[Math.min(dx,dy)+Math.max(dx,dy)/side,Math.max(dx,dy)+.05*Math.min(dx,dy),a*b-w*h,Math.min(x,side-x-w)+Math.min(y,side-y-h),Math.max(x+w,y+h)][settings.metric];
        cost-=settings.edge*((x===0||x+w===side?1:0)+(y===0||y+h===side?1:0));cost+=settings.jitter*random();
        if(cost<best){best=cost;pose=[x,y,w,h,rot];}
      }
    }
    if(!pose){missing.push(...macro.tiles.map(t=>t[0]));continue;}
    const [x,y,w,h,rot]=pose;occupy(x,y,w,h);
    const flattened=macro.tiles.map(([k,u,v,a,b])=>rot?[k,x+v,y+u,b,a]:[k,x+u,y+v,a,b]);
    placed.push(...flattened);recipes.push({pose,labels:macro.tiles.map(t=>t[0])});
  }
  return {side,placed,missing,area:placed.reduce((s,t)=>s+t[3]*t[4],0),recipes};
};
