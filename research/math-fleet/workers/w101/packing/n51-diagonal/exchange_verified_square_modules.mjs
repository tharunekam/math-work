import {gatherSmallRectangles} from "./guillotine_rectangle_subassemblies.mjs";
import {validateRectangle} from "./raw_rectangle_recipes.mjs";

const transpose = tiles=>tiles.map(([k,x,y,w,h])=>[k,y,x,h,w]);
const inventory = tiles=>tiles.reduce((mask,t)=>mask+2**(t[0]-1),0);
const shape = (w,h)=>Math.min(w,h)*1024+Math.max(w,h);

export function indexGeometricModules(initial,squares,maxLabel=51) {
  const groups=new Map();
  function add(w,h,mask,tiles){
    if(w>h){[w,h]=[h,w];tiles=transpose(tiles);}
    const id=shape(w,h);
    if(!groups.has(id))groups.set(id,new Map());
    const group=groups.get(id);
    if(!group.has(mask))group.set(mask,{w,h,mask,lo:mask>>>0,hi:Math.floor(mask/4294967296),tiles});
  }
  for(let k=1;k<=maxLabel;k++)add(k,k+1,2**(k-1),[[k,0,0,k,k+1]]);
  for(const x of initial)add(x.width,x.height,Number.parseInt(x.mask,16),x.tiles);
  for(const x of squares){
    for(const r of gatherSmallRectangles(x.tiles,maxLabel,x.side))add(r.w,r.h,inventory(r.T),r.T);
  }
  return groups;
}

export function exchangeSquareModules(boards,groups,seen,maxLabel=51) {
  let windows=0,probes=0,cells=0;
  const added=[];
  for(const b of boards){
    const full=Number.parseInt(b.mask,16), original=new Map(b.tiles.map(t=>[t[0],t]));
    const pieces=gatherSmallRectangles(b.tiles,maxLabel,b.side);
    for(const[k,, ,w,h]of b.tiles)pieces.push({w,h,T:[[k,0,0,w,h]]});
    for(const r of pieces){
      if(r.T.length===b.tiles.length)continue;
      windows++;
      const old=inventory(r.T),rest=full-old,lo=rest>>>0,hi=Math.floor(rest/4294967296);
      const source=original.get(r.T[0][0]), x=source[1]-r.T[0][1],y=source[2]-r.T[0][2];
      const ids=new Set(r.T.map(t=>t[0]));
      const pool=groups.get(shape(r.w,r.h));
      if(!pool)continue;
      for(const d of pool.values()){
        probes++;
        if((lo&d.lo)||(hi&d.hi))continue;
        const mask=rest+d.mask, hex=mask.toString(16);
        if(seen.has(hex))continue;
        const oriented=r.w===d.w?d.tiles:transpose(d.tiles);
        const tiles=b.tiles.filter(t=>!ids.has(t[0])).concat(oriented.map(([k,a,c,w,h])=>[k,x+a,y+c,w,h]));
        validateRectangle(b.side,b.side,BigInt(mask),tiles);
        cells+=b.side**2;
        seen.add(hex);added.push({side:b.side,mask:hex,tiles});
      }
    }
  }
  return {boards:boards.length,windows,probes,cells,added};
}
