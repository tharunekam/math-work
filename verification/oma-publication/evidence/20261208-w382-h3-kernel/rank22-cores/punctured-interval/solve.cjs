"use strict";

/** Bound a 45-site target by dividing it into one interval and its complement.
 * The complement search tests exact subsets against every four-term AP on the
 * physical board with the fixed left half. A surviving subset of size
 * goal - cap[length] + 1 refutes this specific division.
 */
function buildPuncturedInterval(caps) {
  const events=Array.from({length:45},()=>[]);
  for(let end=45;end<90;end++)for(let d=1;3*d<=end;d++){
    let ll=0,lh=0,rl=0,rh=0;
    for(let k=1;k<=3;k++){
      const p=end-k*d;
      if(p<32)ll|=1<<p;
      else if(p<45)lh|=1<<(p-32);
      else if(p<77)rl|=1<<(p-45);
      else rh|=1<<(p-77);
    }
    events[end-45].push([ll,lh,rl,rh]);
  }
  function prepare(word) {
    const l=word|0,h=Math.floor(word/2**32);
    const alive=[],conflicts=Array.from({length:45},()=>[]);
    for(let i=0;i<45;i++) {
      let forced=false;
      for(const [ll,lh,rl,rh] of events[i])if((l&ll)===ll&&(h&lh)===lh){
        if(rl===0&&rh===0){forced=true;break;}
        conflicts[i].push([rl,rh]);
      }
      if(!forced)alive.push(i);
    }
    return {alive,conflicts};
  }
  function check(board,a,n,limit) {
    const points=board.alive.filter(i=>i<a||i>=a+n);
    let nodes=0;
    function find(start,need,low,high) {
      nodes++;
      if(need===0)return true;
      for(let j=start;j+need<=points.length;j++){
        const i=points[j];
        let ok=true;
        for(const [rl,rh] of board.conflicts[i]){
          if((low&rl)===rl&&(high&rh)===rh){ok=false;break;}
        }
        if(ok&&find(j+1,need-1,i<32?(low|(1<<i)):low,i<32?high:(high|(1<<(i-32)))))return true;
      }
      return false;
    }
    return {proved:!find(0,limit+1,0,0),nodes,count:points.length};
  }
  const intervals=[];
  // The lengths given here all use certified capacities of at most 29 sites.
  for(const n of [24,22,20,26,27,29,18,16,14,12,11,8,7,4]){
    if(caps[n]===undefined)throw Error("missing certified interval capacity");
    for(let a=45-n;a>=0;a--)intervals.push([a,n,caps[n]]);
  }
  function cover(word,goal) {
    const board=prepare(word);
    const running=new Uint8Array(46);
    for(const i of board.alive)running[i+1]=1;
    for(let j=1;j<=45;j++)running[j]+=running[j-1];
    const choices=intervals.map(([a,n,cap])=>{
      const outside=running[45]-(running[a+n]-running[a]);
      return [a,n,cap,outside-(goal-cap)];
    }).filter(x=>x[2]<=goal).sort((a,b)=>a[3]-b[3]);
    let nodes=0,tries=0;
    for(const [a,n,cap] of choices){
      const tested=check(board,a,n,goal-cap);
      nodes+=tested.nodes;tries++;
      if(tested.proved)return {a,n,cap,complement:tested.count,nodes:tested.nodes,tries,all_nodes:nodes};
    }
    return null;
  }
  return {prepare,check,cover};
}
module.exports={buildPuncturedInterval};