'use strict';
const {graphOrbits}=require('./seventeen-diameter-endpoints.cjs');
const {congruentFrames}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
function rangeProp({m:n,w:edges,seed},cap=11,K=9){
 const ids=Array.from({length:n},()=>Array(n).fill(-1)),pairs=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){ids[i][j]=ids[j][i]=pairs.length;pairs.push([i,j]);}
 const top=1<<(K-1),dom=Array(pairs.length).fill(top-1);
 for(const [a,b] of edges)dom[ids[a][b]]=top;if(seed)dom.splice(0,dom.length,...seed);
 const ord=[];
 for(let i=0;i<n;i++){let passed=false,prev=-1;for(let k=1;k<n;k++){
   const e=ids[i][(i+k)%n];
   if(dom[e]===top){passed=true;prev=-1;continue;}
   if(prev>=0)ord.push(passed?[e,prev]:[prev,e]);prev=e;
 }}
 for(;;){let changed=false;for(const [i,j] of ord){
   const a=dom[i],b=dom[j],u=a&((1<<(31-Math.clz32(b)))-1),v=b&~(2*(a&-a)-1);
   if(!u||!v)return {ok:false,rule:"radial"};
   if(u!==a||v!==b)changed=true;
   dom[i]=u;dom[j]=v;
 }if(!changed)break;}
 const circ=[];
 function add(set){for(let i=0;i<circ.length;){let v=circ[i]&set;if(v&&(v&=v-1)&&(v&(v-1))){set|=circ.splice(i,1)[0];i=0;}else i++;}circ.push(set);}
 for(const [i,j] of pairs)for(let c=0;c<n;c++)for(let d=0;d<c;d++){
  if([i,j].includes(c)||[i,j].includes(d)||((i<c&&c<j)!==(i<d&&d<j)))continue;
  const a=dom[ids[i][c]],b=dom[ids[j][c]],u=dom[ids[i][d]],v=dom[ids[j][d]];
  if(a===v&&b===u&&!(a&(a-1))&&!(b&(b-1)))add((1<<i)|(1<<j)|(1<<c)|(1<<d));
 }
 const bits=x=>{let k=0;for(;x;x&=x-1)k++;return k};
 const circle=Math.max(0,...circ.map(bits));if(circle>=cap)return {ok:false,rule:"circular"};return {ok:true,circle,domains:dom,circles:circ};
}
function decide(n,edges,grade,limit,priority) {
 const root=grade({m:n,w:edges});
 if(!root.ok)return {nodes:1,leaves:{[root.rule]:1},frontier:0};
 const order=priority||root.domains.map((_,i)=>i);
 const leaves={},record=x=>{leaves[x]=(leaves[x]||0)+1;};
 let nodes=1,frontier=0;
 function search(d){
  if(nodes>=limit){frontier++;return;}
  let best=-1,width=1e9;
  for(const j of order)if(d[j]&(d[j]-1)){
   let c=0;for(let v=d[j];v;v&=v-1)c++;if(c<width){best=j;width=c;}
  }
  if(best===-1){frontier++;record('complete');return;}
  for(let m=d[best];m;m&=m-1){
   if(nodes>=limit){frontier++;continue;}
   nodes++;const q=d.slice();q[best]=m&-m;
   const v=grade({m:n,w:edges,seed:q});if(!v.ok)record(v.rule);else search(v.domains);
  }
 }
 search(root.domains);return {nodes,leaves,frontier};
}
function makeGrade(cap,K=9){return congruentFrames(arg=>rangeProp(arg,cap,K),cap,9);}
module.exports={rangeProp,decide,makeGrade};
if(require.main===module){
 const n=Number(process.argv[2]||16),limit=Number(process.argv[3]||10000);
 const cap=Number(process.argv[4]||(n===15?10:11)),grade=makeGrade(cap);
 const rows=graphOrbits(n).map((e,i)=>({i,...decide(n,e,grade,limit)}));
 console.log(JSON.stringify({n,cap,limit,rows}));
}
