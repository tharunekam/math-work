'use strict';
function partialExposure(){
 const node=[{h:0,s:false},{h:0,s:true},{h:1,s:false},{h:2,s:false}];
 const states=Array.from({length:256},(_,s)=>[s>>6,(s>>4)&3,(s>>2)&3,s&3]);
 const id=(a,b,c,d)=>64*a+16*b+4*c+d;
 const star=states.map(([a,...neighbors])=>{
   const A=node[a],heights=neighbors.map(b=>node[b].h),hi=Math.max(...heights),lo=Math.min(...heights);
   if(hi>A.h+1||lo<A.h-1||(A.h===1&&hi!==2))return null;
   const covered=A.s||neighbors.some(b=>node[b].s);
   return 4*Number(covered)-(hi===1?7:5)*Number(A.s);
 });
 const choices=states.map(([a,b,x,y])=>{const out=[];for(const [c,d,e,f] of states){
  const w=star[id(a,b,x,f)],v=star[id(b,a,y,c)];if(w===null||v===null)continue;
  out.push([id(c,d,b,e),id(e,f,d,a),w+v]);
 }return out;});
 const neutral=states.map(([a,b,x,y])=>!a&&!b&&x!==3&&y!==3?4*(Number(node[x].s)+Number(node[y].s)):Infinity);
 let old=neutral;
 for(let depth=1;depth<=40;depth++){
  const next=choices.map(cs=>{let best=Infinity;for(const [l,r,c] of cs)best=Math.min(best,old[l]+old[r]+c);return best;});
  if(next.every((v,i)=>v===old[i])){
   if(next[0]!==0)throw Error('negative score in the empty exterior');
   for(let i=0;i<states.length;i++){
     if(next[i]>neutral[i])throw Error('empty branch boundary');
     for(const [left,right,charge] of choices[i])
       if(next[i]>next[left]+next[right]+charge)throw Error('negative Bellman residual');
   }
   return {depth,states:256,transitions:choices.reduce((a,c)=>a+c.length,0),minimumRoot:next[0],potential:next.map(v=>v===Infinity?null:v)};
  }
  old=next;
 }
 throw Error('finite potential failed to stabilize');
}

if(require.main===module) console.log(JSON.stringify(partialExposure()));
module.exports={partialExposure};
