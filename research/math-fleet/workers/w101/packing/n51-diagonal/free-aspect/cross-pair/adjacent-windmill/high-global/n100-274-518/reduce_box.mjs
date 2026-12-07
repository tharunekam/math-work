import {score,improve} from "./guided_overlap.mjs";
import {solveAxis} from "./axis_cut.mjs";

function compressRect(tiles,oldSize,newSize){
  return tiles.map(([k,x,y,w,h])=>[k,
    Math.round(x*(newSize[0]-w)/(oldSize[0]-w)),
    Math.round(y*(newSize[1]-h)/(oldSize[1]-h)),w,h]);
}

function reduceBox(input,oldSize,newSize,seed,attempts=12){
  const clipped=input.map(([k,x,y,w,h])=>[k,Math.min(x,newSize[0]-w),Math.min(y,newSize[1]-h),w,h]);
  let current=compressRect(input,oldSize,newSize);
  if(score(clipped)<score(current))current=clipped;
  let best=current,min=score(current);
  let rnd=seed>>>0;function random(){rnd^=rnd<<13;rnd^=rnd>>>17;rnd^=rnd<<5;return (rnd>>>0)/4294967296;}
  const history=[[0,min]];let last=0;
  for(let j=0;j<attempts&&min>0;j++){
    if(j%5===0)current=best;
    for(let pass=0;pass<8;pass++){
      const axis=1+(pass%2),radius=pass<4?6:22;
      const anchors=current.map(p=>p[axis]+Math.round((random()-.5)*6));
      current=solveAxis(current,newSize[axis-1],axis,radius,null,anchors).tiles;
      const r=score(current);if(r<min){min=r;best=current;history.push([1+j,r]);last=j;}
    }
    if(min===0)break;
    const refined=improve(current,newSize,seed+809*j,4200);
    current=refined.tiles;
    if(refined.score<min){best=current;min=refined.score;history.push([1+j,min]);last=j;}
    if(j-last>=3&&current.length){
      const chosen=Math.floor(random()*current.length),p=current[chosen];
      const copy=current.map(x=>x.slice()),a=copy[chosen];[a[3],a[4]]=[a[4],a[3]];
      a[1]=Math.min(newSize[0]-a[3],Math.max(0,p[1]+Math.round((random()-.5)*22)));
      a[2]=Math.min(newSize[1]-a[4],Math.max(0,p[2]+Math.round((random()-.5)*22)));
      current=copy;
    }
  }
  if(min!==score(best))throw Error('Physical overlap calculation differs');
  return {oldSize,newSize,seed,attempts,overlap:min,history,tiles:best};
}
export {compressRect,reduceBox};
