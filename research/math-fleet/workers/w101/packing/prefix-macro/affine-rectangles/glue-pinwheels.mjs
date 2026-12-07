import { verifyBoard, atTime } from "./interval-rays.mjs";
export function macroCatalogue(defs,maxLabel,sizeLimit){
  const collection=[],seen=new Set(),heightRows=new Map(),dimensions=new Map();
  function register(tiles,w,h,source){
    if(w>sizeLimit||h>sizeLimit||w<1||h<1||tiles.some(x=>x[0]>maxLabel))return;
    const sorted=tiles.map(x=>x[0]).sort((a,b)=>a-b);
    const mask=sorted.reduce((n,k)=>n|(1n<<BigInt(k-1)),0n);
    if(!verifyBoard(w,h,tiles))throw Error("invalid input rectangle");
    for(let q=0;q<2;q++){
      const a=q?h:w,b=q?w:h,key=a+","+b+","+mask.toString(16);
      if(seen.has(key))continue;seen.add(key);
      const entry={id:collection.length,w:a,h:b,mask,source,transpose:q===1,tiles:q?tiles.map(([k,x,y,W,H])=>[k,y,x,H,W]):tiles};
      collection.push(entry);
      if(!heightRows.has(b))heightRows.set(b,[]);heightRows.get(b).push(entry);
      const size=a+","+b;if(!dimensions.has(size))dimensions.set(size,[]);dimensions.get(size).push(entry);
    }
  }
  for(let k=1;k<=maxLabel;k++){
    register([[k,0,0,k,k+1]],k,k+1,{single:k});
    if(k>1)register([[k-1,0,0,k,k-1],[k,0,k-1,k,k+1]],k,2*k,{domino:k});
  }
  for(let i=0;i<defs.length;i++){
    const {z,check}=defs[i];if(!check.allNonnegative)continue;
    for(let t=0;;t++){
      const b=atTime(z,t);if(b.w>sizeLimit||b.h>sizeLimit||b.tiles.some(q=>q[0]>maxLabel))break;
      if(check.integerLabelCollisions.includes(t))continue;
      register(b.tiles,b.w,b.h,{ray:i,t});
    }
  }
  return {collection,heightRows,dimensions};
}
export function pinwheelSquares(catalogue,sizeLimit){
  const {collection,heightRows,dimensions}=catalogue,outputs=new Map();let attempts=0,geometries=0;
  function capture(S,parts,method){
    let mask=0n;for(const [p]of parts){if(mask&p.mask)return;mask|=p.mask}
    let key=mask.toString(16);if(outputs.has(key))return;
    const tiles=parts.flatMap(([p,x,y])=>p.tiles.map(([k,u,v,w,h])=>[k,u+x,v+y,w,h]));
    if(!verifyBoard(S,S,tiles))throw Error("invalid glued square");geometries++;
    outputs.set(key,{side:S,mask:key,components:parts.map(([p,x,y])=>[p.id,x,y]),method,tiles});
  }
  for(const A of collection){
    if(A.w===A.h)capture(A.w,[[A,0,0]],"one");
    for(const B of collection){
      const S=A.w+B.w;if(S>sizeLimit)continue;
      if(A.h===S&&B.h===S){capture(S,[[A,0,0],[B,A.w,0]],"two");continue;}
      if(A.h>=B.h||B.h>=S||A.mask&B.mask)continue;
      for(const D of heightRows.get(S-A.h)||[]){
        if(D.w>=A.w||D.mask&(A.mask|B.mask))continue;
        for(const C of dimensions.get((S-D.w)+","+(S-B.h))||[]){
          if(C.mask&(A.mask|B.mask|D.mask))continue; 
          for(const E of dimensions.get((A.w-D.w)+","+(B.h-A.h))||[]){
            attempts++;capture(S,[[A,0,0],[B,A.w,0],[C,D.w,B.h],[D,0,A.h],[E,D.w,A.h]],"pinwheel");
          }
        }
      }
    }
  }
  return {squares:[...outputs.values()],attempts,geometries};
}
