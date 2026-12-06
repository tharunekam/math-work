'use strict';
const {value}=require('./modular-hexagons.cjs');

class FlowNetwork {
  constructor(size) {
    this.edges=Array.from({length:size},()=>[]);
    this.level=new Int32Array(size);
    this.cursor=new Int32Array(size);
    this.queue=new Int32Array(size);
  }
  add(from,to,cap) {
    const left=this.edges[from],right=this.edges[to];
    const a={to,back:right.length,cap}, b={to:from,back:left.length,cap:0};
    left.push(a);
    right.push(b);
  }
  distances() {
    const {level,queue,edges}=this;
    level.fill(-1);
    level[0]=0;
    queue[0]=0;
    let count=1;
    for(let pos=0;pos<count;pos++){
      const i=queue[pos];
      for(const e of edges[i])if(e.cap>0&&level[e.to]===-1){
        level[e.to]=level[i]+1;
        queue[count++]=e.to;
      }
    }
    return level[1]>=0;
  }
  send(i,limit) {
    if(i===1)return limit;
    const {cursor,level,edges}=this;
    while(cursor[i]<edges[i].length){
      const e=edges[i][cursor[i]];
      if(e.cap&&level[e.to]===level[i]+1){
        const pushed=this.send(e.to,Math.min(e.cap,limit));
        if(pushed){
          e.cap-=pushed;
          edges[e.to][e.back].cap+=pushed;
          return pushed;
        }
      }
      cursor[i]++;
    }
    return 0;
  }
  cut(infinite) {
    while(this.distances()){
      this.cursor.fill(0);
      while(this.send(0,infinite)>0){}
    }
    return this.level;
  }
}
const area=rows=>rows.reduce((sum,width)=>sum+width,0);
function includeCorner(lower,i,j){
  const result=lower.slice();
  for(let k=0;k<=i;k++)result[k]=Math.max(result[k]||0,j+1);
  return result;
}
function excludeCorner(upper,i,j){
  const result=upper.map((w,k)=>k>=i?Math.min(w,j):w);
  while(result.length&&!result.at(-1))result.pop();
  return result;
}
function maximize(upper,lower,f){
  let nodes=2;
  const targets=Array(f[upper.length]).fill(0);
  for(let i=0;i<upper.length;i++){
    targets[i]=Math.max(targets[i],f[upper[i]]);
    for(let j=0;j<f[i+1];j++)targets[j]=Math.max(targets[j],upper[i]);
  }
  const ids=rows=>rows.map(w=>Array.from({length:w},()=>nodes++));
  const A=ids(upper),B=ids(targets),g=new FlowNetwork(nodes);
  const infinite=1+2*area(upper)+area(targets);
  for(const grid of [A,B])for(let i=0;i<grid.length;i++)for(let j=0;j<grid[i].length;j++){
    const node=grid[i][j];
    if(i)g.add(node,grid[i-1][j],infinite);
    if(j)g.add(node,grid[i][j-1],infinite);
    if(grid===B){g.add(node,1,1);continue;}
    g.add(0,node,2);
    if(j<(lower[i]||0))g.add(0,node,infinite);
    g.add(node,B[f[i+1]-1][j],infinite);
    g.add(node,B[i][f[j+1]-1],infinite);
  }
  const level=g.cut(infinite);
  const chosen=grid=>grid.map(row=>row.filter(id=>level[id]>=0).length).filter(Boolean);
  const shape=chosen(A),cost=area(chosen(B));
  return {shape,gain:2*area(shape)-cost};
}
function check(K) {
  const f=Array.from({length:K+1},(_,k)=>value(0,k));
  let visits=0,maxDepth=0;
  function branch(upper,lower,depth){
    visits++;
    maxDepth=Math.max(depth,maxDepth);
    if(area(lower)>K)return;
    const opt=maximize(upper,lower,f);
    if(opt.gain<=0)return;
    if(area(opt.shape)<=K)throw Error('Counterexample: '+JSON.stringify(opt));
    let core=lower.slice(),size=area(core);
    while(size<=K){
      let gain=0,corner;
      for(let i=0;i<opt.shape.length;i++){
        const j=opt.shape[i]-1;
        let added=0;
        for(let h=0;h<=i;h++)added+=Math.max(0,j+1-(core[h]||0));
        if(added>gain){gain=added;corner=[i,j];}
      }
      if(!gain)throw Error('cannot build oversized core');
      core=includeCorner(core,...corner);
      size+=gain;
    }
    let earlier=lower,corners=0;
    for(let i=0;i<core.length;i++){
      if(core[i]<=(core[i+1]||0)||core[i]<=(lower[i]||0))continue;
      const j=core[i]-1;
      branch(excludeCorner(upper,i,j),earlier,depth+1);
      earlier=includeCorner(earlier,i,j);
      corners++;
    }
    if(!corners)throw Error('empty branch certificate');
  }
  branch(Array.from({length:K},(_,i)=>Math.floor(K/(i+1))),[],0);
  return {K,visits,maxDepth};
}
if(require.main===module){
 const result=check(200);
 if(result.visits!==666||result.maxDepth!==38)throw Error('unexpected search tree');
 console.log(result);
}
module.exports={check};
