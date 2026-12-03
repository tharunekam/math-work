import fs from 'node:fs';
import {pathToFileURL} from 'node:url';

// Every quadrant tile that touches a required cell of [0,w) x [0,h) has
// all of its cells in [0,w+2) x [0,h+2). Other boundaries can be closed.
export function cover({width, height, extendRight=2, extendBottom=2,
                       required=()=>true, permittedHole=()=>true, maxHoles=0, maxNodes=Infinity, forced=[], targets=null}) {
  const W = width + extendRight, H = height + extendBottom;
  const idx = (x,y)=>y*W+x;
  const active=new Uint8Array(W*H), occupied=new Uint8Array(W*H);
  let need=targets?.map(([x,y])=>idx(x,y)) ?? [];
  if (targets===null)
    for(let y=0;y<height;y++)for(let x=0;x<width;x++)if(required(x,y))need.push(idx(x,y));
  need.sort((i,j)=>Math.max(i%W,Math.floor(i/W))-Math.max(j%W,Math.floor(j/W)));
  for(const c of need)active[c]=1;
  const sets=[], traces=[], by=Array.from({length:W*H},()=>[]);
  for(let y=0;y<H;y++) for(let x=0;x<W;x++) for(const hy of [-1,1])for(const hx of [-1,1]) {
    if(x+2*hx<0||x+2*hx>=W||y+2*hy<0||y+2*hy>=H)continue;
    const s=[idx(x,y),idx(x+hx,y),idx(x+2*hx,y),idx(x,y+hy),idx(x,y+2*hy)];
    if(!s.some(c=>active[c]))continue;
    const id=sets.length;sets.push(s);traces.push([x,y,hx,hy]);
    for(const c of s)by[c].push(id);
  }
  const avail=Int16Array.from(by,a=>a.length), bad=new Uint8Array(sets.length);
  const undoStack=[];
  function mark(c, d) {
    occupied[c]+=d;
    for(const t of by[c]){
      const before=bad[t];bad[t]+=d;
      if(before===0 || bad[t]===0)for(const e of sets[t])avail[e]-=d;
    }
  }
  const tiles=[],holes=[];
  for(const [x,y] of forced){const c=idx(x,y);holes.push(c);mark(c,1);}
  let nodes=0,solution=null,expired=false;
  function step(budget){
    if(++nodes>maxNodes){expired=true;return false;}
    let best=-1,count=10000;
    let forcedHoleCount=0;
    for(const c of need){
      if(occupied[c])continue;
      const v=avail[c];
      if(v<count){best=c;count=v;}
      if(v===0 && (!permittedHole(c%W,Math.floor(c/W))||++forcedHoleCount>budget))return false;
    }
    if(best<0){
      solution={tiles:tiles.map(t=>traces[t]),holes:holes.map(c=>[c%W,Math.floor(c/W)])};
      return true;
    }
    for(const t of by[best]){
      if(bad[t])continue;
      for(const c of sets[t])mark(c,1);
      tiles.push(t);
      if(step(budget))return true;
      tiles.pop();
      for(const c of sets[t])mark(c,-1);
      if(expired)return false;
    }
    if(budget>0 && permittedHole(best%W,Math.floor(best/W))){
      holes.push(best);mark(best,1);
      if(step(budget-1))return true;
      holes.pop();mark(best,-1);
    }
    return false;
  }
  if(maxHoles>=forced.length)step(maxHoles-forced.length);
  return {nodes, status:solution?'sat':expired?'unknown':'unsat',solution};
}
if(import.meta.url===pathToFileURL(process.argv[1]).href){
  const [start,end,budget,maxNodes,outFile]=process.argv.slice(2);
  for(let k=Number(start);k<=Number(end);k++){
    const r=cover({width:k,height:k,maxHoles:Number(budget),maxNodes:Number(maxNodes||1e7)});
    console.log(k,r.status,r.nodes,JSON.stringify(r.solution?.holes));
    if(outFile&&r.solution)fs.writeFileSync(outFile+'.'+k+'.'+budget+'.json',JSON.stringify(r.solution));
    if(r.status!=='sat')break;
  }
}
