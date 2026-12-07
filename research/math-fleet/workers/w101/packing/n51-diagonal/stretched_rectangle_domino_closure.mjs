import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

export function macroDominoCatalogue(M,sourceRectangles,prior,rounds=1,cap=120000,options={}){
 const {inventory = null, donors = [], dimensionBound = Infinity, retainPartial = false} = options;
 const stateBudget = new Error("state budget");
 let loadingSeeds = true, seedBudgetReached = false;
 const fullMask = inventory === null ? (1n << BigInt(M)) - 1n
   : BigInt("0x" + String(inventory).replace(/^0x/i, ""));
 let availableArea = 0;
 for (let label = 1; label <= M; label++) {
   if (fullMask & (1n << BigInt(label - 1))) availableArea += 2 * label * label;
 }
 const bound = Math.min(dimensionBound, Math.floor(Math.sqrt(availableArea)));
 const nodes=[],lookup=new Map(),edge=new Map(),squareRows=[];
 let cursor=0;const bit=k=>1n<<BigInt(k-1),old=new Set(prior.map(o=>BigInt(o.mask).toString(16)));
 function add(w,h,mask,base,parts){if(mask & ~fullMask)return false;let t=w>h;if(t)[w,h]=[h,w];if(w>bound||h>bound)return false;
  const key=w+"/"+h+"/"+mask.toString(16);if(lookup.has(key))return false;if(nodes.length>=cap){
   if (retainPartial && loadingSeeds) { seedBudgetReached = true; return false; }
   throw stateBudget;
  }
  lookup.set(key,nodes.length);nodes.push({w,h,mask,t,base,parts});if(w===h)squareRows.push(nodes.length-1);return true;
 }
 for(let k=1;k<=M;k++)add(k,2*k,bit(k),[[k,0,0,k,2*k]],null);
 for (const donor of donors) {
   const {w, h, tiles} = donor;
   if (!Number.isSafeInteger(w) || !Number.isSafeInteger(h) || w <= 0 || h <= 0) {
     throw new Error("Invalid donor rectangle");
   }
   let mask = 0n;
   let area = 0;
   for (let index = 0; index < tiles.length; index++) {
     const [label, x, y, width, height] = tiles[index];
     if (![label, x, y, width, height].every(Number.isSafeInteger) || label < 1 ||
         !((width === label && height === 2 * label) ||
           (height === label && width === 2 * label)) ||
         x < 0 || y < 0 || x + width > w || y + height > h || (mask & bit(label))) {
       throw new Error("Invalid donor domino");
     }
     for (let prior = 0; prior < index; prior++) {
       const [, left, bottom, priorWidth, priorHeight] = tiles[prior];
       if (x < left + priorWidth && left < x + width &&
           y < bottom + priorHeight && bottom < y + height) {
         throw new Error("Overlapping donor dominoes");
       }
     }
     mask |= bit(label);
     area += width * height;
   }
   if (area !== w * h) throw new Error("Incomplete donor rectangle");
   add(w, h, mask, tiles, null);
 }
 let additions=0;
 for(const r of sourceRectangles){
  const mx=Math.max(...r.tiles.map(t=>t[0]));
  for(let mult=1;mult*mx<=M;mult++)for(const turn of [false,true]){
   const w=mult*(turn?r.h:r.w),h=2*mult*(turn?r.w:r.h),cells=r.tiles.map(([k,x,y])=>[k*mult,(turn?y:x)*mult,2*(turn?x:y)*mult,k*mult,2*k*mult]),
    mask=cells.reduce((m,p)=>m|bit(p[0]),0n);if(add(w,h,mask,cells,null))additions++;
  }
 }
 function guillotine(){while(cursor<nodes.length){const i=cursor++,p=nodes[i];
  for(const [common,other] of p.w===p.h?[[p.w,p.h]]:[[p.w,p.h],[p.h,p.w]]){
   let arr=edge.get(common);if(!arr){arr=[];edge.set(common,arr);}
   for(const [j,depth,mask] of arr)if(!(p.mask&mask)&&other+depth<=bound)
     add(common,other+depth,p.mask|mask,null,[[i,common,0,0],[j,common,0,other]]);arr.push([i,other,p.mask]);}
 }}
 function windmill(){
  let forms=[],ww=new Map(),hh=new Map(),wh=new Map();
  function push(m,k,v){let row=m.get(k);if(!row){row=[];m.set(k,row);}row.push(v);}
  for(let i=0;i<nodes.length;i++){const p=nodes[i];for(const [w,h] of p.w===p.h?[[p.w,p.h]]:[[p.w,p.h],[p.h,p.w]]){
    const v=[w,h,p.mask,i];forms.push(v);push(ww,w,v);push(hh,h,v);push(wh,w*(bound+1)+h,v);}}
  const empty=[];
  for(const [aw,t,mt,it] of forms)for(const [cw,left,ml,il] of forms){
   if(cw>=aw||t+left>bound||(mt&ml))continue;const gap=aw-cw,H=t+left,use=mt|ml;
   for(const [,q,mc,ic] of ww.get(gap)??empty){
    if(q>=left||use&mc)continue;const all=use|mc;
    for(const [wr,,mr,ir] of hh.get(t+q)??empty){
     if(aw+wr>bound||mr&all)continue;const ok=all|mr;
     for(const [,,mb,ib] of wh.get((gap+wr)*(bound+1)+left-q)??empty)if(!(mb&ok))
      add(aw+wr,H,ok|mb,null,[[it,aw,0,left],[ir,wr,aw,left-q],[ib,gap+wr,cw,0],[il,cw,0,0],[ic,gap,cw,left-q]]);
    }
   }
  }
 }
 const counts=[];let partial=false;
 loadingSeeds=false;
 try {
  if(seedBudgetReached)throw stateBudget;
  guillotine();counts.push([nodes.length,squareRows.length]);
  for(let i=0;i<rounds;i++){let start=nodes.length;windmill();guillotine();counts.push([nodes.length,squareRows.length]);if(nodes.length===start)break;}
 } catch(error) {
  if(error!==stateBudget||!retainPartial)throw error;
  partial=true;counts.push([nodes.length,squareRows.length]);
 }
 function geometry(i){const row=nodes[i];
  if(row.base)return row.t?row.base.map(([k,x,y,w,h])=>[k,y,x,h,w]):row.base;
  const out=[];for(const [j,target,x,y] of row.parts)for(let [k,u,v,w,h] of geometry(j)){
   if(nodes[j].w!==target)[u,v,w,h]=[v,u,h,w];
   out.push(row.t?[k,y+v,x+u,h,w]:[k,x+u,y+v,w,h]);}
  return out;
 }
 if (options.visitRectangles) options.visitRectangles(nodes,geometry,bound);
 const boards=[];
 for(const i of squareRows){const v=nodes[i],key=v.mask.toString(16);if(old.has(key))continue;const tiles=geometry(i),side=v.w,area=tiles.reduce((s,t)=>s+t[3]*t[4],0);
  if(area!==side*side||new Set(tiles.map(t=>t[0])).size!==tiles.length)throw Error("bad board");
  for(let i=0;i<tiles.length;i++){const [k,x,y,w,h]=tiles[i];if(!((w===k&&h===2*k)||(w===2*k&&h===k))||x<0||y<0||x+w>side||y+h>side)throw Error("bad bounds");
   for(let j=0;j<i;j++){const [,a,b,c,d]=tiles[j];if(x<a+c&&a<x+w&&y<b+d&&b<y+h)throw Error("overlap");}}
  boards.push({side,mask:"0x"+key,tiles});
 }
 return {M,bound,additions,counts,oldRecovered:squareRows.length-boards.length,boards,...(partial?{partial:true}:{})};
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const dir = path.dirname(fileURLToPath(import.meta.url));
  const read = name => fs.readFileSync(path.join(dir, name), "utf8");
  const squareRows = read("perfect-square-seeds-21-24.jsonl").trim().split(/\r?\n/).map(JSON.parse);
  const rectangles = JSON.parse(read("selected-perfect-rectangles-9-16.json")).rectangles;
  const prior = JSON.parse(read("domino-windmill-64.json")).boards;
  const sources = [...squareRows.map(([side, tiles]) => ({w:side,h:side,tiles})), ...rectangles];
  const result = macroDominoCatalogue(64, sources, prior, 3);
  console.log(JSON.stringify(result));
}
