// A finite union of grid rectangles is determined by the mixed difference of
// its indicator function. Sum the four signed corner impulses of every piece,
// and compare their coordinates after translations and dihedral symmetries.
export function canonicalPatch(tiles) {
  const x0=Math.min(...tiles.map(t=>t[1])),y0=Math.min(...tiles.map(t=>t[2]));
  const W=Math.max(...tiles.map(t=>t[1]+t[3]))-x0,H=Math.max(...tiles.map(t=>t[2]+t[4]))-y0;
  const corners=new Map, stride=H+1;
  function corner(x,y,d) {const p=x*stride+y;corners.set(p,(corners.get(p)||0)+d);}
  for(const [,xx,yy,w,h] of tiles) {const x=xx-x0,y=yy-y0;
    corner(x,y,1);corner(x+w,y,-1);corner(x,y+h,-1);corner(x+w,y+h,1);}
  const points=[];for(const [p,d] of corners)if(d)points.push([Math.floor(p/stride),p%stride,d]);
  let best=null,mode=0;
  for(let m=0;m<8;m++) {
    const swap=!!(m&4),flipX=!!(m&1),flipY=!!(m&2),w=swap?H:W,h=swap?W:H;
    if(w>h)continue;
    const signed=[];
    for(const [px,py,d] of points){let x=swap?py:px,y=swap?px:py;if(flipX)x=w-x;if(flipY)y=h-y;
      signed.push((x*(h+1)+y)*7+(flipX!==flipY?-d:d)+3);}
    signed.sort((a,b)=>a-b);
    const key=w+'/'+h+'/'+signed.join(',');
    if(best===null||key<best){best=key;mode=m;}
  }
  return {key:best,mode,x0,y0,W,H};
}
export function movePatch(tiles,frame,inverse=false) {
  let {x0,y0,W,H,mode}=frame;
  const swap=!!(mode&4),flipX=!!(mode&1),flipY=!!(mode&2);
  const w=swap?H:W,h=swap?W:H;
  return tiles.map(([k,xx,yy,ww,hh])=>{
    let x=xx,y=yy,a=ww,b=hh;
    if(!inverse){x-=x0;y-=y0;if(swap){[x,y]=[y,x];[a,b]=[b,a];}}
    if(flipX)x=w-x-a;if(flipY)y=h-y-b;
    if(inverse){if(swap){[x,y]=[y,x];[a,b]=[b,a];}x+=x0;y+=y0;}
    return [k,x,y,a,b];
  });
}
export function packedPatchTrade(board,selected,alternative,frame) {
  const keep=board.filter((_,i)=>!(selected&(1<<i)));
  const pieces=keep.concat(movePatch(alternative,frame,true));
  if(new Set(pieces.map(t=>t[0])).size!==pieces.length)return null;
  return pieces;
}
