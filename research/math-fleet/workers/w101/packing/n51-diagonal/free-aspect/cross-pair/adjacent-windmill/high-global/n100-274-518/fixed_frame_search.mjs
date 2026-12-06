/** Repack the entire interior while preserving every certified boundary pose. */
function fixedFrameSearch(tiles,side,frame,iterations,seed,packing) {
  const fixed=frame.map(([k,x,y,width,height])=>({k,x,y,width,height}));
  const labels=fixed.map(p=>p.k),inside=tiles.filter(k=>!labels.includes(k));
  const random=packing.randomGenerator(seed);
  const covered=packing.verify(tiles,side,fixed,false);
  if(covered===side*side)throw Error("No interior packing problem");
  const full=side*side,copy=g=>({order:g.order.slice(),choices:g.choices.slice(),mode:g.mode});
  let current={order:inside.slice().sort((a,b)=>b-a),choices:[],mode:0};
  let value=packing.pack(tiles,side,current,fixed),best=value,bestGenome=copy(current),last=0;
  for(let it=1;it<=iterations&&best.area<full;it++){
    if(it%400===0){current=copy(bestGenome);value=best;}
    const g=copy(current);
    const strength=it%400===1?6:1;
    for(let m=0;m<strength;m++){
      const i=Math.floor(random()*inside.length),j=Math.floor(random()*inside.length);
      const move=random();
      if(move<.58)[g.order[i],g.order[j]]=[g.order[j],g.order[i]];
      else if(move<.82)g.order.splice(j,0,g.order.splice(i,1)[0]);
      else g.choices[g.order[i]]=Math.floor(random()*4);
    }
    if(random()<.07)g.mode=Math.floor(random()*4);
    const v=packing.pack(tiles,side,g,fixed),gain=v.area-value.area+(v.pieces.length-value.pieces.length)/(tiles.length+1);
    if(gain>=0||random()<Math.exp(gain/(400*Math.pow(.006,(it%400)/400)))){value=v;current=g;}
    if(v.area>best.area||(v.area===best.area&&v.pieces.length>best.pieces.length)){best=v;bestGenome=copy(g);last=it;}
  }
  packing.verify(tiles,side,best.pieces,best.area===full);
  return {side,seed,iterations,covered,firstImprovementAt:last,missing:best.missing,area:best.area,pieces:best.pieces};
}
export {fixedFrameSearch};
