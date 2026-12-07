"use strict";

// A free cell whose neighbours on two perpendicular sides are blocked must
// be covered by a tile corner. Yield the complete list for the corner with
// the fewest legal placements. A zero-option corner proves infeasibility.
function cornerOptions(side,words,board,remaining,unused,fits,preferred) {
  let best=null;
  for(let y=0;y<side;y++)for(let j=0;j<words;j++) {
    const idx=y*words+j,v=board[idx];
    if(!v)continue;
    const left=(v<<1)|(j?board[idx-1]>>>31:0);
    const right=(v>>>1)|(j+1<words?board[idx+1]<<31:0);
    for(const dy of [-1,1]){
      const nb=dy<0?(y?board[idx-words]:0):(y+1<side?board[idx+words]:0);
      const vertical=v&~nb;
      if(!vertical)continue;
      for(const dx of [-1,1])for(let cs=vertical&~(dx<0?left:right);cs;cs&=cs-1){
        const x=32*j+31-Math.clz32(cs&-cs),options=[];
        for(let bits=unused;bits;bits&=bits-1){
          const bit=bits&-bits,k=remaining[31-Math.clz32(bit)],hint=preferred.get(k);
          for(let rot=0;rot<=1;rot++){
            const width=k+rot,height=k+1-rot;
            const px=dx<0?x:x-width+1,py=dy<0?y:y-height+1;
            if(fits(px,py,width,height)){
              const score=hint?Math.abs(px-hint.x)+Math.abs(py-hint.y)+Number(hint.width!==width):0;
              options.push({bit,k,x:px,y:py,width,height,score});
            }
          }
          if(best&&options.length>=best.length)break;
        }
        if(!options.length)return [];
        if(!best||options.length<best.length)best=options;
      }
    }
  }
  if(!best)throw Error("Uncovered positive area without a convex corner");
  return best.sort((a,b)=>a.score-b.score);
}
module.exports={cornerOptions};
