import { verifyBoard, atTime } from "./interval-rays.mjs";
import { macroCatalogue } from "./glue-pinwheels.mjs";
export function addStraightJoins(catalogue,depth,sizeLimit,areaLimit){
 const {collection,heightRows,dimensions}=catalogue;
 const seen=new Set(collection.map(q=>q.w+","+q.h+","+q.mask.toString(16)));
 for(const q of collection)if(q.depth===undefined)q.depth=0;
 const staged=[];
 for(const A of collection){
  for(const B of heightRows.get(A.h)||[]){
    if(B.id<=A.id||A.mask&B.mask||Math.max(A.depth,B.depth)!==depth-1)continue;
    const w=A.w+B.w,h=A.h;if(w>sizeLimit||w*h>areaLimit)continue;
    const mask=A.mask|B.mask;
    for(let transpose=0;transpose<=1;transpose++){
      const W=transpose?h:w,H=transpose?w:h,key=W+","+H+","+mask.toString(16);
      if(seen.has(key))continue;seen.add(key);
      let tiles=A.tiles.concat(B.tiles.map(([k,x,y,u,v])=>[k,x+A.w,y,u,v]));
      if(transpose)tiles=tiles.map(([k,x,y,u,v])=>[k,y,x,v,u]);
      staged.push({w:W,h:H,mask,tiles,depth,source:{join:[A.id,B.id],transpose}});
    }
  }
 }
 for(const q of staged){
  q.id=collection.length;collection.push(q);
  if(!heightRows.has(q.h))heightRows.set(q.h,[]);heightRows.get(q.h).push(q);
  let s=q.w+","+q.h;if(!dimensions.has(s))dimensions.set(s,[]);dimensions.get(s).push(q);
 }
 return staged.length;
}
export function fixedSquares(cat,targets,limit=Infinity){
 const {collection,heightRows,dimensions}=cat,byWidth=new Map();const outputs=new Map();let visits=0;
 for(const q of collection){if(!byWidth.has(q.w))byWidth.set(q.w,[]);byWidth.get(q.w).push(q);}
 function save(S,parts,method){let mask=0n,depth=0;
   for(const [p]of parts){if(p.mask&mask)return;mask|=p.mask;depth=Math.max(depth,p.depth||0);}
   const key=mask.toString(16);if(outputs.has(key))return;
   const tiles=parts.flatMap(([p,x,y])=>p.tiles.map(([k,u,v,w,h])=>[k,x+u,y+v,w,h]));
   if(!verifyBoard(S,S,tiles))throw Error("compound witness");
   outputs.set(key,{mask:key,side:S,tiles,components:parts.map(([r,x,y])=>[r.id,x,y]),method,depth});
 }
 for(const S of targets){
  for(const A of collection){
   if(A.w>S||A.h>S)continue;
   if(A.w===S&&A.h===S)save(S,[[A,0,0]],"straight");
   for(const B of byWidth.get(S-A.w)||[]){
    if(A.mask&B.mask)continue;
    if(A.h===S&&B.h===S){save(S,[[A,0,0],[B,A.w,0]],"straight");continue;}
    if(A.h>=B.h||B.h>=S)continue;
    for(const D of heightRows.get(S-A.h)||[]){
     if(D.w>=A.w||D.mask&(A.mask|B.mask))continue;
     const center=dimensions.get((A.w-D.w)+","+(B.h-A.h));if(!center)continue;
     for(const C of dimensions.get((S-D.w)+","+(S-B.h))||[]){
      if(C.mask&(A.mask|B.mask|D.mask))continue;
      for(const E of center){visits++;if(visits>limit)throw Error("pair cap");save(S,[[A,0,0],[B,A.w,0],[C,D.w,B.h],[D,0,A.h],[E,D.w,A.h]],"pinwheel");}
     }
    }
   }
  }
 }
 return {squares:[...outputs.values()],centerVisits:visits};
}
// Complete run: macroCatalogue(first85.concat(additional24),52,222), then
// addStraightJoins(catalogue,depth,222,40000) for depth 1,2,3; fixedSquares
// on every integer side from 1 to 222. Input ray files accompany this script.
