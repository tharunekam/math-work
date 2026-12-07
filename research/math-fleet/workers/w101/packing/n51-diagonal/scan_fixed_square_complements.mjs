import {rectangularSubsetIndex,coverFixedRemainder} from "./fixed_anchor_square_closure.mjs";
import {coverRectangle} from "./free_rectangle_cover.mjs";

// An initial collection of verified complete squares can also supply inner
// rectangle leaves. All catalogue geometry is fixed for an entire scan:
// newly discovered squares receive replayable recipes but do not change
// which later calls are counted as complete in the original family.
export function makeComplementScanner(archive,rawRows,anchorMasks) {
  const {size,value,words}=archive.columns(64), area=Array.from({length:4},()=>new Uint32Array(65536)), pop=new Uint8Array(65536);
  for(let a=1;a<65536;a++){
    const bit=a&-a,k=32-Math.clz32(bit);pop[a]=1+pop[a^bit];
    for(let l=0;l<4;l++){const label=k+16*l;area[l][a]=area[l][a^bit]+label*(label+1);}
  }
  const catalogue=new Set(),donors=rawRows.map(([w,h,mask])=>({width:Math.min(w,h),height:Math.max(w,h),mask,bits:BigInt("0x"+mask)}));
  for(let i=0;i<size;i++){
    const m=value(i),a=words[0][i],b=words[1][i],side=Math.sqrt(area[0][a&65535]+area[1][a>>>16]+area[2][b&65535]+area[3][b>>>16]);
    if(!Number.isInteger(side))throw Error("Non-square area in verified source catalogue");
    catalogue.add(m);donors.push({width:side,height:side,mask:m.toString(16),bits:m});
  }
  const fetch=rectangularSubsetIndex(donors);
  const ordered=[...new Set(anchorMasks)].map(m=>{
    if(!catalogue.has(m))throw Error("Anchor absent from geometric catalogue");
    return {m,max:m.toString(2).length,count:pop[Number(m>>51n)]};
  }).sort((a,b)=>b.count-a.count||a.max-b.max||(a.m<b.m?-1:1));
  const seen=new Set(catalogue);
  function scan(n,begin=0,end=Infinity,stateCap=30000,pairCap=400000){
    const target=(1n<<BigInt(n))-1n,rows=ordered.filter(r=>r.max<=n),limit=Math.min(end,rows.length);
    let partial=0,empty=0,pairs=0,states=0,maximumSquares=0,finished=0;
    const learned=[],complete=[],partialAnchors=[];
    for(let i=begin;i<limit;i++){
      const first=rows[i].m,novel=[];
      const r=coverFixedRemainder(target,first,fetch,coverRectangle,stateCap,pairCap,row=>{
        const bits=BigInt("0x"+row.mask);
        if(!seen.has(bits)){seen.add(bits);novel.push(row.mask);}
      });
      if(novel.length){
        const rem=target^first,encountered=new Set(novel);
        const replay=coverRectangle(rem,r.bound,r.bound,fetch(rem),stateCap,pairCap,true,true);
        for(const sq of replay.squares)if(encountered.delete(sq.mask))learned.push({prefix:n,anchor:r.anchor,...sq});
        if(encountered.size)throw Error("Identical square-recipe replay did not reproduce discovery");
      }
      if(r.closure==="partial"){partial++;partialAnchors.push(r.anchor);}
      if(!r.squares)empty++;
      pairs+=r.pairs;states+=r.rectangles;maximumSquares=Math.max(maximumSquares,r.squares);finished=i+1;
      if(r.witness.length){complete.push(r);break;}
    }
    return {n,begin,end:limit,candidates:rows.length,lastExamined:finished?finished-1:null,partial,partialAnchors,
      noCompatibleSquare:empty,rectanglePairs:pairs,rectangleStates:states,maximumSquares,learned,complete};
  }
  return {size,scan};
}