/** Seed arbitrary rectangle sequence pairs from an integral skyline packing. */
function shelfSeed(rectangles,side,seed,randomness=.22){
  let state=seed>>>0;function random(){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)/4294967296;}
  const skyline=new Int32Array(side),placed=[];
  const order=rectangles.map(([a,b],i)=>[i,(a*b)**.55*(1+randomness*(random()-.5))])
      .sort((a,b)=>b[1]-a[1]).map(x=>x[0]);
  for(const i of order){
    const [a,b]=rectangles[i];let best=null;
    for(const [w,h]of a===b?[[a,b]]:[[a,b],[b,a]]){
      if(w>side)continue;const xs=new Set([0,side-w]);
      for(let x=1;x<side;x++)if(skyline[x]!==skyline[x-1]){if(x+w<=side)xs.add(x);if(x>=w)xs.add(x-w);}
      for(const x of xs){
        let y=0,sum=0;for(let k=x;k<x+w;k++){y=Math.max(y,skyline[k]);sum+=skyline[k];}
        const waste=w*y-sum,score=y+h+.65*waste/w+random()*.2;
        if(!best||score<best.score)best={x,y,w,h,score};
      }
    }
    if(!best)throw Error('Rectangle wider than strip');
    const{x,y,w,h}=best;placed.push([i,x,y,w,h]);for(let k=x;k<x+w;k++)skyline[k]=y+h;
  }
  return {width:side,height:Math.max(...skyline),tiles:placed.sort((a,b)=>a[0]-b[0])};
}
function startState(rects,side,seed,fromCoordinates){
  const initial=shelfSeed(rects,side,seed),raw=fromCoordinates(initial.tiles);
  raw.turn=initial.tiles.map(([i,x,y,w])=>w===rects[i][0]?0:1);
  return {initial,state:raw};
}
function unpackMacros(rectangles,placed){
  const cells=[];
  for(const [i,x,y,width,height]of placed){
    const [u,v,mask,original]=rectangles[i];
    if(!((width===u&&height===v)||(width===v&&height===u)))throw Error('Wrong macro dimensions');
    for(const [k,X,Y,w,h]of original)cells.push(width===u?[k,x+X,y+Y,w,h]:[k,x+Y,y+X,h,w]);
  }return cells;
}
export {shelfSeed,startState,unpackMacros};
