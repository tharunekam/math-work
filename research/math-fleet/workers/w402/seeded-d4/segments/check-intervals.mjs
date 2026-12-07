import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const sha=text=>createHash("sha256").update(text).digest("hex");
function replayInterval(root,excluded,pivots,longMask,startPosition,startOffset,oneSplit) {
 const options={back:0,interior:false,width:false};
 const metrics={pathVisits:0, reverseBitVisits:0, interiorTests:0, calls:0, depthStops:0};
 const rows=[],tape=[];let cursor=startOffset;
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
 function visit(g,depth){const pos=startPosition+rows.length;rows.push({g,depth});if(pos>=803&&(!oneSplit||depth===1))throw Error("graph proof overruns final position");if(oneSplit&&depth>1)return;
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
 visit(root,1);return {rows,tape,cursor,metrics};
}
function auditDeclarations(source,registered,negative,replay) {
  const number=raw=>Number(raw),marked=registered.match(/def root : Board := ⟨(\d+), (0x[0-9a-f]+)⟩/);
  const pivots=BigInt(registered.match(/then (0x[0-9a-f]+) else 0/)[1]);
  const longMask=BigInt(registered.match(/def includeLong[\s\S]*?\((0x[0-9a-f]+)\s*:\s*Nat\)/)[1]);
  const excluded=Array.from(negative.match(/def edges : List \(Nat × Nat\) := \[([^\n]+)\]/)[1]
    .matchAll(/\((\d+), (\d+)\)/g),m=>[Number(m[1]),Number(m[2])]);
  if(excluded.length!==13)throw Error("missing diagram has the wrong edge count");
  function decode(n,bits){
    const size=Number(n),field=BigInt(bits);
    return Array.from({length:size},(_,i)=>Number((field>>BigInt(22*i))&((1n<<BigInt(size))-1n)));
  }
  const boards=new Map();
  for(const hit of source.matchAll(/^def board(\d+) : Board := (?:root|⟨(\d+), (0x[0-9a-f]+)⟩)$/gm))
    boards.set(number(hit[1]),hit[2]?decode(hit[2],hit[3]):decode(marked[1],marked[2]));
  const splits=new Map();
  for(const hit of source.matchAll(/theorem split(\d+) : W402.MemoSegments.splitMatches\n    \(segmentProgram.decode board(\d+) (\d+) (\d+)\) \[([^\]]*)\] (\d+) = true/g)){
    if(hit[1]!==hit[2]||hit[1]!==hit[3])throw Error("mismatched declared split index");
    splits.set(number(hit[1]),{start:number(hit[4]),after:number(hit[6]),
      children:Array.from(hit[5].matchAll(/board(\d+)/g),m=>number(m[1]))});
  }
  const claims=new Map();
  for(const hit of source.matchAll(/theorem visit(\d+) :\n    segmentProgram.visit (\d+) board(\d+) ⟨(\d+), (\d+), \.empty⟩ = some ⟨(\d+), (\d+), \.empty⟩/g)){
    if(hit[1]!==hit[3]||hit[1]!==hit[4])throw Error("mismatched visit index");
    claims.set(number(hit[1]),{fuel:number(hit[2]),before:number(hit[5]),end:number(hit[6]),tail:number(hit[7])});
  }
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),visited=new Set();
  let ground=0,branches=0,nodes=0,edges=0,largest=0,pathVisits=0;
  function check(index){
    if(visited.has(index))throw Error("duplicate subtree entry");
    visited.add(index);
    const claim=claims.get(index),split=splits.get(index),initial=boards.get(index);
    if(!claim||!initial)throw Error("missing source declaration");
    const result=replay(initial,excluded,pivots,longMask,index,claim.before,Boolean(split));
    pathVisits+=result.metrics.pathVisits;
    if(split){
      branches++;nodes++;
      if(claim.before!==split.start||result.cursor!==split.after||result.rows.length!==split.children.length+1)
        throw Error("split outputs differ "+index);
      let position=index+1,offset=split.after;
      for(let j=0;j<split.children.length;j++){
        const child=split.children[j],next=claims.get(child);
        if(child!==position||next.before!==offset||claim.fuel!==next.fuel+1||!same(result.rows[j+1].g,boards.get(child)))
          throw Error("child graph, fuel or cursor differs "+child);
        check(child);edges++;position=next.end;offset=next.tail;
      }
      if(position!==claim.end||offset!==claim.tail)throw Error("split endpoint differs "+index);
    }else{
      ground++;const length=result.rows.length;nodes+=length;largest=Math.max(largest,length);
      if(length!==claim.end-index||claim.tail!==result.cursor||Math.max(...result.rows.map(n=>n.depth))>claim.fuel||length>24)
        throw Error("complete ground subtree differs "+index);
    }
  }
  check(0);
  if(visited.size!==106||visited.size!==claims.size||visited.size!==boards.size||branches!==splits.size||
      nodes!==803||claims.get(0).before!==0||claims.get(0).end!==803||claims.get(0).tail!==2381)
    throw Error("incomplete segmented trace");
  return {declared_visits:claims.size,internal_splits:branches,complete_ground_subtrees:ground,
    ordered_subtree_boundaries:edges,total_checked_graphs:nodes,largest_ground_subtree:largest,
    path_visits:pathVisits,final_position:803,final_offset:2381};
}
const source=read("./Seed2139.lean"),result=auditDeclarations(source,read("../forbidden/Seed2139.lean"),read("../forbidden/NegativeCheck.lean"),replayInterval);
const saved=JSON.parse(read("./interval-audit.json"));
if(sha(source)!==saved.source_sha256||JSON.stringify(result)!==JSON.stringify(saved.result))throw Error("original interval audit changed");
console.log(JSON.stringify(result,null,2));
