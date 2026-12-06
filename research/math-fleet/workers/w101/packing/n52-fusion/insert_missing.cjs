"use strict";
const {cost}=require("./reflection_cut.cjs");

// Minimize the additional pair-overlap area of each missing tile over every
// legal integer origin and both orientations. Keep the packed tiles fixed.
function insertMissing(side,tiles,missing) {
  let board=tiles.map(p=>({...p}));
  for(const k of missing){
    const stride=side+1,sums=new Int32Array(stride*stride);
    for(const {x,y,width,height} of board){
      const x1=x+width,y1=y+height;
      sums[y*stride+x]++;sums[y*stride+x1]--;sums[y1*stride+x]--;sums[y1*stride+x1]++;
    }
    for(let y=0;y<side;y++)for(let x=0;x<side;x++){
      const i=y*stride+x;sums[i]+=(x?sums[i-1]:0)+(y?sums[i-stride]:0)-(x&&y?sums[i-stride-1]:0);
    }
    const prefix=new Int32Array(stride*stride);
    for(let y=0;y<side;y++){let s=0;for(let x=0;x<side;x++){
      s+=sums[y*stride+x];prefix[(y+1)*stride+x+1]=prefix[y*stride+x+1]+s;
    }}
    let smallest=Infinity,pick=null;
    for(const width of [k,k+1]){
      const height=2*k+1-width;
      for(let y=0;y+height<=side;y++)for(let x=0;x+width<=side;x++){
        const value=prefix[(y+height)*stride+x+width]-prefix[(y+height)*stride+x]-
          prefix[y*stride+x+width]+prefix[y*stride+x];
        if(value<smallest){smallest=value;pick={k,x,y,width,height};}
      }
    }
    if(!pick||cost([...board,pick])-cost(board)!==smallest)throw Error("Wrong placement area");
    board.push(pick);
  }
  return board;
}
module.exports={insertMissing};