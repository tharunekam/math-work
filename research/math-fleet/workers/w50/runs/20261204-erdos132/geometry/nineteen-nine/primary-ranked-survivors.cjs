'use strict';
function decide(n,edges,grade,limit,priority) {
 const root=grade({m:n,w:edges});
 if(!root.ok)return {nodes:1,leaves:{[root.rule]:1},frontier:0};
 const order=priority||root.domains.map((_,i)=>i);
 const leaves={},record=x=>{leaves[x]=(leaves[x]||0)+1;};
 let nodes=1,frontier=0;const words=[];
 function search(d){
  if(nodes>=limit){frontier++;return;}
  let best=-1,width=1e9;
  for(const j of order)if(d[j]&(d[j]-1)){
   let c=0;for(let v=d[j];v;v&=v-1)c++;if(c<width){best=j;width=c;}
  }
  if(best===-1){frontier++;record('complete');words.push(d.map(v=>31-Math.clz32(v)).join(''));return;}
  for(let m=d[best];m;m&=m-1){
   if(nodes>=limit){frontier++;continue;}
   nodes++;const q=d.slice();q[best]=m&-m;
   const v=grade({m:n,w:edges,seed:q});if(!v.ok)record(v.rule);else search(v.domains);
  }
 }
 search(root.domains);return {nodes,leaves,frontier,words};
}
module.exports={decide};
