'use strict';
function choose(G,words,moves,active,n,L){
 const aim=BigInt(L)*1000000000n,scale=256n*BigInt(n*n),first=active[0];if(first===undefined)throw Error('no survivor');
 for(let part=0;part<4;part++){const p=G.at(words[first],part),score=i=>moves[i].reduce((s,[a,b])=>s+BigInt(p.cost[a][b]),BigInt(p.base));if(scale*score(first)<=aim)continue;
 const remaining=[];let minimum=null;for(const i of active){const v=score(i);if(scale*v>aim){if(minimum===null||v<minimum)minimum=v;}else remaining.push(i);}
 return {remaining,step:{first,part,removed:active.length-remaining.length,minimum:String(minimum)}};}return {remaining:active,step:null};}
function moves(words){return words.map(f=>f.flatMap((v,i)=>v===i?[]:[[i,v]]));}
module.exports={choose,moves};
