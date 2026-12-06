"use strict";
const {bestSeparatePair,overlap,energy}=require("./separate_pair.cjs");

// Optimize against a symmetric matrix of integer overlap prices; report only
// the actual unweighted area, independently recomputed after each new record.
// Persistent collisions become more expensive. The next pair can then move
// even when doing so temporarily increases the true area overlap.
function guidedPairs(side,start,steps,seed){
  let state=seed>>>0;const rand=()=>((state=Math.imul(state,1664525)+1013904223>>>0)/4294967296);
  let board=start.map(p=>({...p})),best=board.slice(),score=energy(board),bestScore=score;
  const n=board.length,price=Array.from({length:n},()=>Array(n).fill(1)),history=[[0,score]];
  let lastImprove=0,penaltyRounds=0;
  for(let it=1;it<=steps&&bestScore>0;it++){
    const bad=Array(n).fill(0),pairs=[];
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){
      const area=overlap(board[i],board[j]);if(!area)continue;
      const charge=area*price[i][j];bad[i]+=charge;bad[j]+=charge;pairs.push([i,j,area]);
    }
    if(!pairs.length)break;
    if((it-lastImprove)%11===0){
      const value=pairs.map(([i,j,v])=>v/price[i][j]);const max=Math.max(...value);
      pairs.forEach(([i,j],p)=>{if(value[p]>=max*.76){price[i][j]++;price[j][i]++;}});
      penaltyRounds++;
    }
    const edges=pairs.map(([i,j,v])=>price[i][j]*Math.sqrt(v));
    let pick=rand()*edges.reduce((a,b)=>a+b,0),index=0;
    while(index<edges.length-1&&pick>=edges[index])pick-=edges[index++];
    let [i,j]=pairs[index];
    if(rand()<.52)[i,j]=[j,i];
    if(rand()<.89){j=Math.floor(rand()*(n-1));if(j>=i)j++;}
    const move=bestSeparatePair(side,board,i,j,rand,price);
    if(!move)continue;
    let before=price[i][j]*overlap(board[i],board[j]);
    for(let k=0;k<n;k++)if(k!==i&&k!==j)before+=price[i][k]*overlap(board[i],board[k])+price[j][k]*overlap(board[j],board[k]);
    const extra=move.cost-before,temperature=4+24*Math.max(0,1-(it%230)/230)**3;
    if(extra>0&&rand()>=Math.exp(-extra/temperature))continue;
    board[i]=move.a;board[j]=move.b;score=energy(board);
    if(score<bestScore){best=board.slice();bestScore=score;history.push([it,score]);lastImprove=it;}
  }
  if(energy(best)!==bestScore)throw Error("Guided objective or geometry mismatch");
  return {energy:bestScore,best,history,penaltyRounds};
}
module.exports={guidedPairs};
