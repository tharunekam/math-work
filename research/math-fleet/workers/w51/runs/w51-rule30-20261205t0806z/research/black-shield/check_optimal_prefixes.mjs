import {readFile} from "node:fs/promises";

async function prefixCover(data,delay){
 const {root,nodes}=data.decision_diagram,levels=7+nodes.length;
 const min=new Uint8Array(levels),max=new Uint8Array(levels);for(let i=0;i<7;i++)min[i]=max[i]=i;
 for(let i=7;i<levels;i++){const n=nodes[i-7];min[i]=Math.min(min[n.lo],min[n.hi]);max[i]=Math.max(max[n.lo],max[n.hi]);}
 function split(node,k,b){if(node<7)return node;const v=nodes[node-7];if(v.variable<k)throw Error("unread variable");return v.variable>k?node:b?v.hi:v.lo;}
 function reset(word,d){for(let k=0;k<d;k++)word=(((word<<1)|1)^(word|(word>>>1)))>>>0;return word>>>2;}
 const results=[];
 for(let pattern=0;pattern<128;pattern++){
   const d=delay[pattern];if(d<6)continue;const final=20+d+2,hist=new Array(final+1).fill(0),widths=new Array(final+1).fill(0);
   let initial=root,visits=0,leaves=0,words=0;for(let j=0;j<7;j++)initial=split(initial,j,(pattern>>>j)&1);
   function visit(w,k,old,after){
      visits++;widths[k]++;
      if(2*d+max[after]<=17+min[old]){hist[k]++;leaves++;words+=2**(final-k);return;}
      if(k===final)throw Error("violation "+w);
      for(let bit=0;bit<=1;bit++){
         const x=w+bit*2**k,a=k<20?split(old,k,bit):old,j=k-d-2;
         const b=j>=0&&j<20?split(after,j,(reset(x,d)>>>j)&1):after;
         visit(x,k+1,a,b);
      }
   }
   visit(pattern,7,initial,root);
   if(words!==2**(final-7))throw Error("incomplete cover");
   results.push({pattern,d,visits,leaves,words,end_width:final,hist,widths});await new Promise(r=>setTimeout(r,0));
 }
 return{total_visits:results.reduce((n,x)=>n+x.visits,0),total_leaves:results.reduce((n,x)=>n+x.leaves,0),total_words:results.reduce((n,x)=>n+x.words,0),patterns:results};
}

const [scoreSource,delaySource]=process.argv.slice(2);
if(!scoreSource||!delaySource)throw Error("Supply optimal-pair-twenty.json and W51BlackPairDelay.lean");
const data=JSON.parse(await readFile(scoreSource,"utf8"));
const table=BigInt((await readFile(delaySource,"utf8")).match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number(table>>BigInt(4*i)&15n));
console.log(JSON.stringify(await prefixCover(data.table,delay),null,2));
