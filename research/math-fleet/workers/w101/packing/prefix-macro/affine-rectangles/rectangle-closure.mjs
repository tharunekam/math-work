import { verifyBoard } from "./interval-rays.mjs";
export function restrictCatalogue(base,mask,side){
 const rows=base.collection.filter(x=>(x.mask&mask)===x.mask&&x.w<=side&&x.h<=side);
 const collection=[],heightRows=new Map(),dimensions=new Map();
 for(const item of rows){const q={...item,id:collection.length};collection.push(q);
 const h=q.h,s=q.w+","+q.h;if(!heightRows.has(h))heightRows.set(h,[]);heightRows.get(h).push(q);
 if(!dimensions.has(s))dimensions.set(s,[]);dimensions.get(s).push(q);
 }
 return {collection,heightRows,dimensions};
}
export function closeRectangles(cat,sideLimit,maximum=100000,maxRounds=Infinity){
 const {collection,dimensions,heightRows}=cat,seen=new Set(collection.map(q=>q.w+","+q.h+","+q.mask.toString(16)));
 const history=[];
 for(let round=1;;round++){
  const n=collection.length,byWidth=new Map(),pending=[];
  for(const q of collection){if(!byWidth.has(q.w))byWidth.set(q.w,[]);byWidth.get(q.w).push(q);}
  function add(w,h,mask,parts,method){
    for(let trans=0;trans<2;trans++){
     const W=trans?h:w,H=trans?w:h,key=W+","+H+","+mask.toString(16);
     if(seen.has(key))continue;seen.add(key);
     if(n+pending.length>=maximum)throw Error("rectangle-closure limit");
     let tiles=parts.flatMap(([p,x,y])=>p.tiles.map(([k,l,b,a,c])=>[k,l+x,b+y,a,c]));
     if(trans)tiles=tiles.map(([k,x,y,a,c])=>[k,y,x,c,a]);
     if(!verifyBoard(W,H,tiles))throw Error("rectangle replay");
     pending.push({w:W,h:H,mask,tiles,depth:round,source:{method,parts:parts.map(([p,x,y])=>[p.id,x,y]),trans}});
    }
  }
  for(const A of collection){
   for(const B of heightRows.get(A.h)||[]){
    if(B.id<=A.id||A.w+B.w>sideLimit||A.mask&B.mask)continue;
    add(A.w+B.w,A.h,A.mask|B.mask,[[A,0,0],[B,A.w,0]],"cut");
   }
   for(const E of collection){
    if(E.w>=A.w||A.h+E.h>=sideLimit||A.mask&E.mask)continue;
    const right=heightRows.get(A.h+E.h),left=byWidth.get(A.w-E.w);
    if(!right||!left)continue;
    const ae=A.mask|E.mask;
    for(const B of right){
     const w=A.w+B.w;if(w>sideLimit||B.mask&ae)continue;
     const aeb=ae|B.mask;
     for(const D of left){
      const h=A.h+D.h;if(h>sideLimit||D.h<=E.h||D.mask&aeb)continue;
      for(const C of dimensions.get((w-D.w)+","+(h-B.h))||[]){
       if(C.mask&(aeb|D.mask))continue;
       add(w,h,aeb|D.mask|C.mask,[[A,0,0],[B,A.w,0],[C,D.w,B.h],[D,0,A.h],[E,D.w,A.h]],"pinwheel");
      }
     }
    }
   }
  }
  history.push({round,before:n,straight:pending.filter(q=>q.source.method==="cut").length,pinwheel:pending.filter(q=>q.source.method==="pinwheel").length});
  for(const q of pending){q.id=collection.length;collection.push(q);if(!heightRows.has(q.h))heightRows.set(q.h,[]);heightRows.get(q.h).push(q);const k=q.w+","+q.h;if(!dimensions.has(k))dimensions.set(k,[]);dimensions.get(k).push(q);}
  if(!pending.length||round>=maxRounds)return history;
 }
}
