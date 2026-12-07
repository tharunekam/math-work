import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {verifiedBoards} from "../forbidden/independent.mjs";
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const sha=text=>createHash("sha256").update(text).digest("hex");
const expected=JSON.parse(read("./search-comparisons.json"));
const raw=read("../forbidden/Seed2139.lean"), negative=read("../forbidden/NegativeCheck.lean");
const pivots=BigInt(raw.match(/then (0x[0-9a-f]+) else 0/)[1]);
const longMask=BigInt(raw.match(/def includeLong[\s\S]*?\((0x[0-9a-f]+)\s*:\s*Nat\)/)[1]);
const excluded=Array.from(negative.match(/def edges : List \(Nat × Nat\) := \[([^\n]+)\]/)[1].matchAll(/\((\d+), (\d+)\)/g),m=>[Number(m[1]),Number(m[2])]);
const compare=(actual,reference)=>{if(JSON.stringify(actual)!==JSON.stringify(reference))throw Error("original replay differs");};
function boundedWalkAudit(options,root,excluded,pivots,longMask) {
 const metrics={pathVisits:0, reverseBitVisits:0, interiorTests:0, calls:0, depthStops:0};
 const rows=[],tape=[];let cursor=0;
 function count(v){v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return (v+(v>>>4)&0xf0f0f0f)*0x1010101>>>24;}
 function edge(g,u,v){const b=g.slice();if(v===b.length)b.push(0);b[u]|=1<<v;b[v]|=1<<u;return b;}
 function prune(g,u,targets,past=null,depths=[3,7,15]) {
   const width=g.length;metrics.calls++;
   let interior=0;
   if(options.interior) {
     for(let i=0;i<width;i++){metrics.interiorTests++;if((g[i]&(g[i]-1))!==0)interior|=1<<i;}
   }
   const levels=[targets];
   for(let i=1;i<=options.back;i++){
     let next=0,mask=levels[i-1];
     while(mask){const bit=mask&-mask;mask^=bit;next|=g[31-Math.clz32(bit)];metrics.reverseBitVisits++;}
     levels.push(next);
   }
   function dfs(v,used,left) {
     metrics.pathVisits++;
     let choices=g[v]&~used;if(v===u&&past!==null)choices&=past;
     if(left===1){targets&=~choices;return;}
     if(options.interior)choices&=interior;
     if(left-1<=options.back)choices&=levels[left-1];
     while(choices&&targets){
       const bit=1<<(31-Math.clz32(choices));choices^=bit;
       dfs(31-Math.clz32(bit),used|bit,left-1);
     }
   }
   for(const d of depths)if(targets){
     if(d>=width&&options.width){metrics.depthStops++;continue;}
     dfs(u,1<<u,d);
   }
   return targets;
 }
 function analyze(g,pivot,dep=[3,7,15]){
   const degrees=g.map(count),high=degrees.reduce((m,d,i)=>m|(d>=4?1<<i:0),0),need=(pivot<2?2:3)-degrees[pivot];let initial=0;
   for(let t=2;t<g.length;t++)if(t!==pivot&&!(g[pivot]&(1<<t))&&!(degrees[t]>=3&&(g[t]&(3|high))))initial|=1<<t;
   const available=prune(g,pivot,initial,null,dep);return {need,available,minimum:Math.max(0,need-count(available))};
 }
 function visit(g,depth){const pos=rows.length;rows.push({g,depth});if(pos>803)throw Error("tree grew");
   if(excluded.every(([i,j])=>g[i]&(1<<j))){tape.push(23);return;}
   const degrees=g.map(count),high=degrees.reduce((m,d,i)=>m|(d>=4?1<<i:0),0);
   if(g.some((row,i)=>degrees[i]>=4&&(row&high))){tape.push(22);return;}
   const eligible=degrees.map((d,i)=>d<(i<2?2:3)?i:-1).filter(v=>v>=0);
   if(!eligible.length)throw Error("unclosed");
   const n=eligible.length===1?0:32-Math.clz32(eligible.length-1);
   const rank=Number((pivots>>BigInt(cursor))&((1n<<BigInt(n))-1n));cursor+=n;
   const u=eligible[rank];if(u===undefined)throw Error("pivot out of range");tape.push(u);
   const depths=(longMask>>BigInt(pos))&1n?[3,7,15]:[3,7];const {need,available}=analyze(g,u,depths);const groups=[],by=new Map();
   for(let i=2;i<g.length;i++)if(available&(1<<i)){if(!by.has(g[i])){const group=[];groups.push(group);by.set(g[i],group);}by.get(g[i]).push(i);}
   function choose(index,old,left){if(index<groups.length){for(let k=0;k<=Math.min(left,groups[index].length);k++)choose(index+1,old.concat(groups[index].slice(0,k)),left-k);return;}
     if(g.length+left>21)return;let next=g,past=0;for(const v of old){if(past&&!prune(next,u,1<<v,past,depths))return;next=edge(next,u,v);past|=1<<v;}
     for(let k=0;k<left;k++)next=edge(next,u,next.length);visit(next,depth+1);}
   choose(0,[],need);
 }
 visit(root,1);return {metrics,tape,cursor,nodes:rows.length};
}
function embedPattern(graph,edges,limit=100000) {
 const n=graph.length, all=(1<<n)-1, pattern=Array(13).fill(0), mapped=Array(13).fill(-1);
 for(const [a,b] of edges){pattern[a]|=1<<b;pattern[b]|=1<<a}
 function pop(x){let count=0;while(x){x&=x-1;count++}return count}
 const degrees=graph.map(pop),minimum=pattern.map(pop),base=minimum.map(d=>degrees.reduce((mask,actual,i)=>actual>=d?mask|(1<<i):mask,0));
 mapped[0]=0;mapped[1]=1;let visits=0;
 function extend(used,remaining){
   if(++visits>limit)throw Error("embedding search bound exceeded");
   if(!remaining)return true;
   let width=n+1, pick=-1, choices=0;
   for(let i=2;i<13;i++)if(remaining&(1<<i)){
     let mask=base[i]&~used, previous=pattern[i]&~remaining;
     while(previous&&mask){const bit=previous&-previous;previous^=bit;mask&=graph[mapped[31-Math.clz32(bit)]];}
     const size=pop(mask);
     if(!size)return false;
     if(size<width){width=size;pick=i;choices=mask}
   }
   while(choices){
     const bit=choices&-choices;choices^=bit;
     mapped[pick]=31-Math.clz32(bit);
     if(extend(used|bit,remaining^(1<<pick)))return true;
   }
   mapped[pick]=-1;return false;
 }
 const found=(base[0]&1)&&(base[1]&2)&&extend(3,((1<<13)-1)^3);
 return {image:found?mapped.slice():null,visits};
}
function subgraphImage(small,large,limit){
 const n=small.length,m=large.length,all=(1<<n)-1,mapped=Array(n).fill(-1),bigmask=(1<<m)-1;
 if(n>m)return {image:null,calls:0,truncated:false};
 function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
 const dl=large.map(pop),ds=small.map(pop),domains=ds.map(d=>dl.reduce((mask,x,i)=>mask|(x>=d?1<<i:0),0));
 if(!(domains[0]&1)||!(domains[1]&2)||(small[0]&2)&&!(large[0]&2))return {image:null,calls:0,truncated:false};
 let work=0,limitHit=false;
 mapped[0]=0;mapped[1]=1;
 function search(todo,used){
   if(++work>limit){limitHit=true;return false;}
   if(!todo)return true;
   let scan=todo,best=-1,smallest=m+1,most=0,choices=0;
   while(scan){const bit=scan&-scan;scan^=bit;const v=31-Math.clz32(bit);
     let allowed=domains[v]&~used,bound=small[v]&~todo;
     while(bound&&allowed){const e=bound&-bound;bound^=e;allowed&=large[mapped[31-Math.clz32(e)]];}
     const count=pop(allowed);
     if(!count)return false;
     if(count<smallest||(count===smallest&&ds[v]>most)){best=v;choices=allowed;smallest=count;most=ds[v];}
   }
   while(choices&&!limitHit){const e=choices&-choices;choices^=e;
     mapped[best]=31-Math.clz32(e);
     if(search(todo^(1<<best),used|e))return true;
   }
   mapped[best]=-1;return false;
 }
 const success=search(all^3,3);
 return {image:success?mapped.slice():null,calls:work,truncated:limitHit};
}
const end=verifiedBoards.map(({depth},i)=>{
  let finish=i+1;
  while(finish<verifiedBoards.length&&verifiedBoards[finish].depth>depth)finish++;
  return finish;
});
const negativeMatches=[],distanceCounts={};
let assignmentVisits=0,maxAssignmentVisits=0;
for(const [i,{g}] of verifiedBoards.entries()){
  const result=embedPattern(g,excluded,100000);
  assignmentVisits+=result.visits;maxAssignmentVisits=Math.max(maxAssignmentVisits,result.visits);
  if(result.image){
    const image=result.image;
    if(new Set(image).size!==13||image[0]!==0||image[1]!==1||
        excluded.some(([u,v])=>!(g[image[u]]&(1<<image[v]))))throw Error("invalid excluded-graph embedding");
    negativeMatches.push(i);
  }
  let seen=1,front=1,d=0;
  while(front&&!(front&2)){
    let remaining=front,near=0;
    while(remaining){const bit=remaining&-remaining;remaining^=bit;near|=g[31-Math.clz32(bit)];}
    front=near&~seen;seen|=front;d++;
  }
  if(!front)throw Error("disconnected marks");
  distanceCounts[d]=(distanceCounts[d]||0)+1;
}
compare(distanceCounts,expected.fixed_mark_distance_counts);
compare(negativeMatches.length,expected.excluded_diagram_embedding.matches);
compare(assignmentVisits,expected.excluded_diagram_embedding.backtracking_nodes);
compare(maxAssignmentVisits,expected.excluded_diagram_embedding.maximum_nodes_per_board);
const reverse=[];
for(const row of expected.reverse_masks){
  const result=boundedWalkAudit(row.op,verifiedBoards[0].g,excluded,pivots,longMask);
  compare(result.nodes,803);compare(result.cursor,2381);compare(sha(result.tape.join(",")),expected.pivot_tape_sha256);
  reverse.push({op:row.op,...result.metrics});
}
compare(reverse,expected.reverse_masks);
const open=[],retained=[],witnesses=[];
let calls=0,truncated=0,checked=0,saved=0,nodes=0;
for(let i=0;i<verifiedBoards.length;){
  while(open.length&&end[open.at(-1)]<=i)retained.push(open.pop());
  const g=verifiedBoards[i].g;nodes++;let found=null;
  if(end[i]-i>=2)for(const j of retained){
    const small=verifiedBoards[j].g;if(small.length>g.length)continue;
    const result=subgraphImage(small,g,150);
    calls+=result.calls;truncated+=Number(result.truncated);
    if(!result.image)continue;
    const image=result.image;
    if(new Set(image).size!==small.length||image.some(v=>v<0||v>=g.length)||image[0]!==0||image[1]!==1)
      throw Error("invalid placed injection");
    for(let u=0;u<small.length;u++)for(let v=0;v<small.length;v++)if(small[u]&(1<<v)){
      checked++;if(!(g[image[u]]&(1<<image[v])))throw Error("absent copied edge");
    }
    found={position:i,source:j,end:end[i],image};break;
  }
  open.push(i);if(found){witnesses.push(found);saved+=end[i]-i-1;i=end[i];}else i++;
}
const copies={before:803,after:nodes,saved,confirmed_copies:witnesses.length,
  physical_checked_directed_edges:checked,backtrack_nodes:calls,per_pair_limit:150,
  truncated_pairs:truncated,witness_sha256:sha(JSON.stringify(witnesses))};
compare(copies,expected.edge_expansion_copies);
console.log(JSON.stringify({boards:verifiedBoards.length,negativeMatches,assignmentVisits,maxAssignmentVisits,copies},null,2));
