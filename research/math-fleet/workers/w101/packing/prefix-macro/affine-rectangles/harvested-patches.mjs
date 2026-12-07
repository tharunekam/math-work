import { verifyBoard } from "./interval-rays.mjs";
export function rectangularPatches(board){
 const xs=[...new Set(board.tiles.flatMap(q=>[q[1],q[1]+q[3]]))].sort((a,b)=>a-b), patches=[];
 for(let i=0;i<xs.length-1;i++)for(let j=i+1;j<xs.length;j++){
  const x=xs[i],r=xs[j],touch=board.tiles.filter(q=>q[1]<r&&x<q[1]+q[3]);
  const ys=[...new Set(touch.flatMap(q=>[q[2],q[2]+q[4]]))].sort((a,b)=>a-b).filter(y=>!touch.some(q=>q[2]<y&&y<q[2]+q[4]));
  for(let b=0;b<ys.length-1;b++)for(let t=b+1;t<ys.length;t++){
   const y=ys[b],h=ys[t]-y,inside=touch.filter(q=>q[2]>=y&&q[2]+q[4]<=ys[t]);
   if(inside.some(q=>q[1]<x||q[1]+q[3]>r)||inside.length===board.tiles.length||!inside.length)continue;
   const area=inside.reduce((s,q)=>s+q[3]*q[4],0);if(area!==(r-x)*h)throw Error("patch area");
   patches.push({x,y,w:r-x,h,mask:inside.reduce((s,q)=>s|(1n<<BigInt(q[0]-1)),0n)});
  }
 }
 return patches;
}
export function exchangeClosure(seed,donors,limit){
 const bank=new Map(seed.map(q=>[q.mask,q])),queue=[...bank.keys()],trace=[];
 let i=0,totalPatches=0,updates=0;
 while(i<queue.length&&bank.size<limit){
  const b=bank.get(queue[i++]),original=BigInt("0x"+b.mask);
  for(const patch of rectangularPatches(b)){totalPatches++;
   const keep=original^patch.mask;for(const d of donors.dimensions.get(patch.w+","+patch.h)||[]){
    if(keep&d.mask||patch.mask===d.mask)continue;
    const key=(keep|d.mask).toString(16);if(bank.has(key))continue;
    const tiles=b.tiles.filter(q=>(patch.mask&(1n<<BigInt(q[0]-1)))===0n).concat(d.tiles.map(([k,x,y,w,h])=>[k,patch.x+x,patch.y+y,w,h]));
    if(!verifyBoard(b.side,b.side,tiles))throw Error("invalid rectangle exchange");
    bank.set(key,{mask:key,side:b.side,tiles,origin:b.mask,patch:[patch.x,patch.y,patch.w,patch.h,patch.mask.toString(16)],donor:d.mask.toString(16)});
    queue.push(key);updates++;if(bank.size>=limit)break;
   }
   if(bank.size>=limit)break;
  }
 }
 return {seed:seed.length,searched:i,totalPatches,updates,reachedLimit:bank.size>=limit,squares:[...bank.values()]};
}
export function harvestPatches(boards,catalogue,maxLabel){
 const {collection,dimensions,heightRows}=catalogue,seen=new Set(collection.map(q=>q.w+","+q.h+","+q.mask.toString(16)));
 let additives=0,found=0;
 for(const b of boards){
  for(const p of rectangularPatches(b)){
   if(p.mask>>BigInt(maxLabel))continue;found++;
   for(let j=0;j<2;j++){const w=j?p.h:p.w,h=j?p.w:p.h,key=w+","+h+","+p.mask.toString(16);
    if(seen.has(key))continue;seen.add(key);
    let tiles=b.tiles.filter(q=>p.mask&(1n<<BigInt(q[0]-1))).map(([k,x,y,W,H])=>[k,x-p.x,y-p.y,W,H]);if(j)tiles=tiles.map(([k,x,y,W,H])=>[k,y,x,H,W]);
    if(!verifyBoard(w,h,tiles))throw Error("patch harvest");
    const q={w,h,mask:p.mask,tiles,id:collection.length,depth:0,source:{board:b.mask,patch:[p.x,p.y,p.w,p.h],transpose:j}};
    collection.push(q);if(!dimensions.has(w+","+h))dimensions.set(w+","+h,[]);dimensions.get(w+","+h).push(q);if(!heightRows.has(h))heightRows.set(h,[]);heightRows.get(h).push(q);additives++;
   }
  }
 }
 return {found,additives};
}
