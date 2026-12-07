"use strict";
function regularPairParents(parent,common,targetOldH) {
 const n=11,full=2047,R=parent.R,H=parent.H,set=new Set(H),bits=t=>{const a=[];for(;t;t&=t-1)a.push(31-Math.clz32(t&-t));return a;},pc=new Uint8Array(2048);for(let m=1;m<2048;m++)pc[m]=pc[m&(m-1)]+1;
 if(R.length!==11||H.length!==targetOldH||common<1||common>2)throw Error("invalid marked parent parameters");
 const ord=[],r=Array(n).fill(0),inc=Array(n).fill(0);for(let i=0;i<n;i++){if((R[i]>>i&1)||R[i]>2047)throw Error("arc mask");for(const j of bits(R[i])){if(R[j]>>i&1)throw Error("reciprocal arc");inc[j]|=1<<i;}}
 for(let t=0;t<=full;t++)if(pc[t]===3){const v=bits(t),fork=v.some(i=>(R[i]&(t^(1<<i)))===(t^(1<<i)));if(fork&&set.has(t))throw Error("hole fork");if(fork)continue;const w=set.has(t)?-1:1;if(w===1)ord.push(t);for(const i of v)r[i]+=w;}
 if(ord.length!==93+H.length)throw Error("twice-deleted signed count");
 const spec=[];for(let i=0;i<n;i++)for(let j=0;j<=i;j++){const w=r.map((d,k)=>d-25+Number(i===k)+Number(j===k));if(w.every(a=>a>=-1&&a<=1)&&w.filter(v=>v===-1).length===common&&w.filter(v=>v===1).length===6+common)spec.push([i,j]);}
 const lifted=[],stats={slackMarkings:spec.length,matchingCosts:0,marked:0,signedRegular:0,legal:0};if(!spec.length)return {stats,lifted};
 const holes=8-H.length,add=31+holes,need=55-add-holes;if(holes<0||holes>2)throw Error("unexpected first new hole count");
 const wt=R.map(m=>pc[m]),cost=new Uint8Array(2048);
 for(let m=1;m<=full;m++)cost[m]=cost[m&(m-1)]+wt[31-Math.clz32(m&-m)];
 for(let I=0;I<=full;I++){
  if(cost[I]>need)continue;const avail=full^I,init=r.map((d,i)=>d+10-31-pc[I&inc[i]]-((I>>i&1)?wt[i]:0));
  for(let O=avail;;O=(O-1)&avail){
   const k=pc[O];if(cost[I]+k*(k-1)/2===need){
    stats.matchingCosts++;const d=init.map((z,i)=>z-((O>>i&1)?k-1:0));
    if(d.every(v=>v>=0&&v<=2*holes&&!(v&1))&&d.reduce((a,b)=>a+b,0)===4*holes){
     stats.marked++;const ends=d.flatMap((v,i)=>Array(v/2).fill(i)),candidates=[];
     if(holes===0)candidates.push([]);
     if(holes===1&&ends[0]!==ends[1])candidates.push([(1<<ends[0])|(1<<ends[1])]);
     if(holes===2){const seen=new Set();for(const j of [1,2,3]){const e=[(1<<ends[0])|(1<<ends[j]),[1,2,3].filter(i=>i!==j).reduce((a,i)=>a|(1<<ends[i]),0)].sort((a,b)=>a-b);if(e[0]===e[1]||e.some(a=>pc[a]!==2)||seen.has(e.join()))continue;seen.add(e.join());candidates.push(e);}}
     function fork(p){const [i,j]=bits(p);return (p&O)===p||((I>>i&1)&&(R[i]>>j&1))||((I>>j&1)&&(R[j]>>i&1));}
     for(const marked of candidates){if(marked.some(fork))continue;stats.signedRegular++;
      if(ord.some(t=>!marked.some(p=>(p&t)===p)&&bits(t).every(i=>!fork(t^(1<<i)))))continue;stats.legal++;
      lifted.push({R:R.map((m,i)=>m|(((I>>i)&1)<<n)).concat([O]),H:H.concat(marked.map(p=>p|(1<<n)))});
     }
    }
   }if(!O)break;
  }
 }return {stats,lifted};
}
function fastRegularPairParents(parent,common,targetOldH) {
 const n=11,full=2047,R=parent.R,H=parent.H,set=new Set(H),bits=t=>{const a=[];for(;t;t&=t-1)a.push(31-Math.clz32(t&-t));return a;},pc=new Uint8Array(2048);for(let m=1;m<2048;m++)pc[m]=pc[m&(m-1)]+1;
 if(R.length!==11||H.length!==targetOldH||common<1||common>2)throw Error("invalid marked parent parameters");
 const ord=[],r=Array(n).fill(0),inc=Array(n).fill(0);for(let i=0;i<n;i++){if((R[i]>>i&1)||R[i]>2047)throw Error("arc mask");for(const j of bits(R[i])){if(R[j]>>i&1)throw Error("reciprocal arc");inc[j]|=1<<i;}}
 for(let t=0;t<=full;t++)if(pc[t]===3){const v=bits(t),fork=v.some(i=>(R[i]&(t^(1<<i)))===(t^(1<<i)));if(fork&&set.has(t))throw Error("hole fork");if(fork)continue;const w=set.has(t)?-1:1;if(w===1)ord.push(t);for(const i of v)r[i]+=w;}
 if(ord.length!==93+H.length)throw Error("twice-deleted signed count");
 const spec=[];for(let i=0;i<n;i++)for(let j=0;j<=i;j++){const w=r.map((d,k)=>d-25+Number(i===k)+Number(j===k));if(w.every(a=>a>=-1&&a<=1)&&w.filter(v=>v===-1).length===common&&w.filter(v=>v===1).length===6+common)spec.push([i,j]);}
 const lifted=[],stats={slackMarkings:spec.length,matchingCosts:0,marked:0,signedRegular:0,legal:0};if(!spec.length)return {stats,lifted};
 const holes=8-H.length,add=31+holes,need=55-add-holes;if(holes<0||holes>2)throw Error("unexpected first new hole count");
 const choose=Array.from({length:n+1},()=>Array(n+1).fill(0));
 for(let v=0;v<=n;v++){choose[v][0]=1;for(let k=1;k<=v;k++)choose[v][k]=choose[v-1][k-1]+choose[v-1][k];}
 const valid=v=>v>=0&&v<=2*holes&&!(v&1);
 const wt=R.map(m=>pc[m]),cost=new Uint8Array(2048);
 for(let m=1;m<=full;m++)cost[m]=cost[m&(m-1)]+wt[31-Math.clz32(m&-m)];
 for(let I=0;I<=full;I++){
  if(cost[I]>need)continue;const avail=full^I,init=r.map((d,i)=>d+10-31-pc[I&inc[i]]-((I>>i&1)?wt[i]:0));
  for(let k=0;k<=pc[avail];k++){
   if(cost[I]+k*(k-1)/2!==need)continue;
   stats.matchingCosts+=choose[pc[avail]][k];
   let must=0,maybe=0,impossible=false;
   for(let j=0;j<n;j++){
    const outside=valid(init[j]),inside=Boolean(avail&(1<<j))&&valid(init[j]-(k-1));
    if(!outside&&!inside){impossible=true;break;}
    if(!outside)must|=1<<j;else if(inside)maybe|=1<<j;
   }
   if(impossible||pc[must]>k||pc[must|maybe]<k)continue;
   for(let sub=maybe;;sub=(sub-1)&maybe){const O=must|sub;if(pc[O]===k){
    const d=init.map((z,i)=>z-((O>>i&1)?k-1:0));
    if(d.every(v=>v>=0&&v<=2*holes&&!(v&1))&&d.reduce((a,b)=>a+b,0)===4*holes){
     stats.marked++;const ends=d.flatMap((v,i)=>Array(v/2).fill(i)),candidates=[];
     if(holes===0)candidates.push([]);
     if(holes===1&&ends[0]!==ends[1])candidates.push([(1<<ends[0])|(1<<ends[1])]);
     if(holes===2){const seen=new Set();for(const j of [1,2,3]){const e=[(1<<ends[0])|(1<<ends[j]),[1,2,3].filter(i=>i!==j).reduce((a,i)=>a|(1<<ends[i]),0)].sort((a,b)=>a-b);if(e[0]===e[1]||e.some(a=>pc[a]!==2)||seen.has(e.join()))continue;seen.add(e.join());candidates.push(e);}}
     function fork(p){const [i,j]=bits(p);return (p&O)===p||((I>>i&1)&&(R[i]>>j&1))||((I>>j&1)&&(R[j]>>i&1));}
     for(const marked of candidates){if(marked.some(fork))continue;stats.signedRegular++;
      if(ord.some(t=>!marked.some(p=>(p&t)===p)&&bits(t).every(i=>!fork(t^(1<<i)))))continue;stats.legal++;
      lifted.push({R:R.map((m,i)=>m|(((I>>i)&1)<<n)).concat([O]),H:H.concat(marked.map(p=>p|(1<<n)))});
     }
    }
   }if(!sub)break;
   }
  }
 }return {stats,lifted};
}
module.exports={regularPairParents,fastRegularPairParents};
