export function advance(pattern,options={},pending=null){
 const limit=options.maxNodes??250000,method=options.method??"narrow",maxVertices=options.capOrder??21,clipped=options.cap??Infinity;
 const pop=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 const firstBit=x=>31-Math.clz32(x&-x);
 const root=Array(pattern.order).fill(0);
 for(const [u,v] of pattern.edges){if(!(v>=0&&v<u&&u<root.length)||root[u]&(1<<v))throw Error("invalid seed edge");root[u]|=1<<v;root[v]|=1<<u;}
 const grow=(g,u,v)=>{const n=g.slice();if(v===n.length)n.push(0);n[u]|=1<<v;n[v]|=1<<u;return n;};
 const stats={nodes:0,expanded:0,highPair:0,shortage:0,pruneCalls:0,rejectedPairs:0,maxDepth:0,maxBranch:0,pivots:0,positiveFull:0};
 const bits=[],tape=[],increment=[];const frontier=pending??[{g:root,depth:1}];
 let prev=0,byte=0,shift=0;const clock=Date.now();
 const tick=(rank,width)=>{for(let i=0;i<width;i++){byte|=((rank>>>i)&1)<<shift;if(++shift===8){bits.push(byte);byte=0;shift=0;}}};
 function prune(g,u,targets,previous=null){
  function walk(v,used,rem){
   stats.pruneCalls++;
   if(rem===0){targets &= ~(1<<v);return;}
   let candidates=(previous!==null&&v===u?g[v]&previous:g[v])&~used;
   if(rem===1){targets&=~candidates;return;}
   while(candidates&&targets){const flag=candidates&-candidates;candidates^=flag;walk(31-Math.clz32(flag),used|flag,rem-1);}
  }
  for(const d of [3,7,15]){if(!targets)break;walk(u,1<<u,d);}
  return targets;
 }
 function domain(g,deg,high,u,exact){
  let eligible=0,unsaturated=0;
  for(let w=2;w<g.length;w++){if(w!==u&&!(g[u]&(1<<w))&&!(deg[w]>=3&&(options.cubic||(g[w]&(3|high))))){eligible|=1<<w;unsaturated++;}}
  const allowed=exact?prune(g,u,eligible):eligible;
  const groups=[],byRow=new Map();
  for(let w=2;w<g.length;w++)if(allowed&(1<<w)){
   let group=byRow.get(g[w]);if(!group){group=[];byRow.set(g[w],group);groups.push(group);}group.push(w);
  }
  const need=(u<2?2:3)-deg[u],room=maxVertices-g.length;
  let ways=[1,...new Array(need).fill(0)];
  for(const group of groups){
   const next=new Array(need+1).fill(0);
   for(let i=0;i<=need;i++)for(let k=0;k<=Math.min(group.length,need-i);k++)next[i+k]+=ways[i];
   ways=next;
  }
  let estimated=0;
  for(let k=Math.max(0,need-room);k<=need;k++)estimated+=ways[k];
  return {u,need,room,groups,allowed,estimated,unsaturated};
 }
 const caches=Array.from({length:(options.horizon??2)+1},()=>new Map());
 function least(g,depth,cutoff){
  if(depth===0)return 1;
  const cache=caches[depth],key=g.join(",");if(cache.has(key))return cache.get(key);
  const degrees=g.map(pop);let high=0;
  for(let i=0;i<g.length;i++)if(degrees[i]>=4)high|=1<<i;
  if(g.some((row,i)=>degrees[i]>=4&&(row&high)))return 1;
  const choices=[];for(let i=0;i<g.length;i++)if(degrees[i]<(i<2?2:3)&&(i<2||(degrees[0]>=2&&degrees[1]>=2)))choices.push(domain(g,degrees,high,i,true));
  choices.sort((a,b)=>a.estimated-b.estimated||a.u-b.u);
  let best=cutoff;
  for(const d of choices){const found=1+assess(g,d,depth-1,best-1);if(found<best){best=found;if(best===1)break;}}
  if(best<cutoff)cache.set(key,best);
  return best;
 }
 function assess(g,d,depth,cutoff){
  let score=0;
  function expand(i,old,remaining){
   if(score>=cutoff)return;
   if(i<d.groups.length){
    const group=d.groups[i];for(let k=0;k<=Math.min(group.length,remaining);k++)expand(i+1,old.concat(group.slice(0,k)),remaining-k);
   }else if(remaining<=d.room){
    let next=g,past=0;for(const v of old){if(past&&!prune(next,d.u,1<<v,past))return;next=grow(next,d.u,v);past|=1<<v;}
    for(let i=0;i<remaining;i++)next=grow(next,d.u,next.length);
    score+=least(next,depth,cutoff-score);
   }
  }
  expand(0,[],d.need);return score;
 }
 function process(g,depth){
  stats.nodes++;
  stats.maxDepth=Math.max(stats.maxDepth,depth);
  const deg=g.map(pop);
  let high=0;
  for(let i=0;i<g.length;i++)if(deg[i]>=4)high|=1<<i;
  if(g.some((row,i)=>deg[i]>=4&&(row&high))){stats.highPair++;tape.push(22);return;} if(options.nearClosure&&((g[0]|g[1])&high)){stats.nearHigh=(stats.nearHigh||0)+1;tape.push(23);return;}
  const eligible=[];
  for(let i=0;i<g.length;i++)if(deg[i]<(i<2?2:3))eligible.push(i);
  if(!eligible.length){stats.positiveFull++;throw Error("surviving graph "+JSON.stringify(g));}
  const permitted=eligible.filter(v=>v<2||(deg[0]>=2&&deg[1]>=2));
  const ordered=permitted.map(u=>domain(g,deg,high,u,false)).sort((a,b)=>a.estimated-b.estimated||a.u-b.u); const choices=ordered.slice(0,options.candidates??4).map(x=>domain(g,deg,high,x.u,true)).sort((a,b)=>a.estimated-b.estimated||a.u-b.u);
  let selected=null,best=Infinity;
  const horizon=options.horizon??2;
  for (const d of choices){
    const value=assess(g,d,horizon-1,best);
    if(value<best){best=value;selected=d;if(!best)break;}
  }
  if(!selected)throw Error("missing pivot");
  const {u,need,room,groups}=selected;
  tape.push(u);stats.pivots++;
  const x=eligible.indexOf(u),w=eligible.length<=1?0:32-Math.clz32(eligible.length-1);
  tick(x,w);increment.push(w);
  let children=0; const batch=[];
  function choose(index,old,remaining){
   if(index===groups.length){
    if(remaining>room)return;
    let next=g,past=0;
    for(const target of old){
     if(past&&!prune(next,u,1<<target,past)){stats.rejectedPairs++;return;}
     next=grow(next,u,target);past|=1<<target;
    }
    for(let fresh=0;fresh<remaining;fresh++)next=grow(next,u,next.length);
    if(++children>clipped)throw Error("branch budget");
    batch.push({g:next,depth:depth+1});
    return;
   }
   const group=groups[index];
   for(let k=0;k<=Math.min(group.length,remaining);k++)choose(index+1,old.concat(group.slice(0,k)),remaining-k);
  }
  choose(0,[],need);
  for(let k=batch.length-1;k>=0;k--)frontier.push(batch[k]);
  if(children){stats.expanded++;stats.maxBranch=Math.max(stats.maxBranch,children);}else stats.shortage++;
 }
 let failure=null;try{while(frontier.length&&stats.nodes<limit&&(stats.nodes%256!==0||Date.now()-clock<(options.seconds??12)*1000)){const {g,depth}=frontier.pop();process(g,depth);}}catch(e){failure=String(e);}return {complete:frontier.length===0&&!failure,failure,stats,tape,frontier};
}
