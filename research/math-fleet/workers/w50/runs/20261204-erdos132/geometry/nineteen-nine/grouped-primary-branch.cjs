'use strict';
function groupedDecide(n,edges,grade,limit,priority){
 const id=Array.from({length:n},()=>[]);let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=id[j][i]=k++;
 const D=new Set(edges.map(([a,b])=>id[a][b])),sides=[];for(let i=0;i<n;i++)for(const sign of [-1,1]){const s=[];for(let j=1;j<n;j++){const e=id[i][(i+sign*j+n*2)%n];if(D.has(e))break;s.push(e);}if(s.length>=2)sides.push(s);}
 const bits=Array.from({length:512},(_,v)=>{let n=0;for(;v;v&=v-1)n++;return n;});
 const root=grade({m:n,w:edges});if(!root.ok)return {nodes:1,leaves:{[root.rule]:1},frontier:0};let nodes=1,frontier=0;const leaves={};
 function count(S,d,cap){let old=Array(10).fill(0);old[0]=1;for(const e of S){const t=Array(10).fill(0);let sum=0;for(let a=1;a<=9;a++){sum+=old[a-1];if(d[e]&(1<<(a-1)))t[a]=Math.min(cap,sum);}old=t;}return Math.min(cap,old.reduce((s,v)=>s+v,0));}
 function visit(d){if(nodes>=limit){frontier++;return;}let best=-1,w=10;for(const i of priority){const c=bits[d[i]];if(c>1&&c<w){w=c;best=i;}}
  if(best<0){frontier++;leaves.complete=(leaves.complete||0)+1;return;}let selected=[best],quality=Math.log2(w);
  for(const S of sides){let unknown=0;for(const e of S)if(bits[d[e]]>1)unknown++;if(unknown<2)continue;const q=count(S,d,33);if(!q){leaves['radial-sequence']=(leaves['radial-sequence']||0)+1;return;}if(q>32)continue;const score=Math.log2(q)/unknown;if(score<quality-1e-8){quality=score;selected=S;}}
  const initial=d.slice();function trySeq(j,last){if(j===selected.length){if(nodes>=limit){frontier++;return;}nodes++;const q=grade({m:n,w:edges,seed:initial.slice()});if(!q.ok)leaves[q.rule]=(leaves[q.rule]||0)+1;else visit(q.domains);return;}
   const e=selected[j];for(let m=d[e]&~((1<<last)-1);m;m&=m-1){const b=m&-m;initial[e]=b;trySeq(j+1,32-Math.clz32(b));}initial[e]=d[e];}
  trySeq(0,0);
 }visit(root.domains);return {nodes,leaves,frontier};
}
module.exports={groupedDecide};