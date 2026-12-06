import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {popcount} from './prefix_maxima.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));

function prunedRejection(early,threshold,caps,subproblemLimit=3000) {
  const width=45, rules=Array.from({length:width},()=>[]);
  const bits=Array.from({length:width},(_,i)=>i<32?[1<<i,0]:[0,1<<(i-32)]);
  for(let third=0;third<width;third++)for(let d=1;2*d<=third&&third+d<width;d++){
    let lo=0,hi=0;for(const i of [third-2*d,third-d,third]){lo|=bits[i][0];hi|=bits[i][1];}
    rules[third].push([lo,hi,...bits[third+d]]);
  }
  function search(i,lo,hi,bl,bh,need){
    if(!need)throw Error("physical projection admitted a forbidden target");
    if(i===width||caps[width-i]<need)return [1,1,0];
    // For every remaining interval charge the smaller of its ordinary
    // capacity and its actual number of unbanned physical positions.
    const remain=width-i;
    function room(begin,end){
      const len=end-begin;
      if(!len)return 0;
      function below(a,b,x){
        if(a===b)return 0;
        const widthMask=b-a===32?0xffffffff:(2**(b-a)-1);
        return popcount((x>>>a)&widthMask);
      }
      const blocked=below(Math.min(begin,32),Math.min(end,32),bl)+below(Math.max(0,begin-32),Math.max(0,end-32),bh);
      return Math.min(caps[len],len-blocked);
    }
    if(room(i,45)<need)return [1,1,0];
    const widths=[6,11,16];
    for(const k of widths){
      const mid=Math.min(i+k,45);if(room(i,mid)+room(mid,45)<need)return [1,1,0];
    }
    let [nodes,pieces,joins]=search(i+1,lo,hi,bl,bh,need);
    const [l,h]=bits[i];
    if(!(bl&l)&&!(bh&h)){
      const nl=lo|l,nh=hi|h;let nbl=bl,nbh=bh;
      for(const [tl,th,el,eh] of rules[i])if((nl&tl)===tl&&(nh&th)===th){nbl|=el;nbh|=eh;}
      const [n,u,j]=search(i+1,nl,nh,nbl,nbh,need-1);nodes+=n;pieces+=u;joins+=j;
    }
    nodes++;
    if(nodes<=subproblemLimit){return [nodes,1,0];}
    return [nodes,pieces,joins+1];
  }
  const [nodes,units,joins]=search(0,0,0,(2**22-1)^early,0,threshold);
  return {early,threshold,nodes,units,joins};
}
const caps=read('../census/maxima-through-45.json').caps,plan=read('pruned-projections.json');
for (const p of [21,22]) {
  assert.equal(plan[p].length,256);
  for (const {early,threshold,new_left,...totals} of plan[p]) {
    assert.equal(threshold,41-p);assert(new_left>0);
    assert.deepEqual(prunedRejection(early,threshold,caps),{early,threshold,...totals});
  }
}
console.log('512 geometric rejections reproduced');
