import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const sha=content=>createHash("sha256").update(content).digest("hex");
const manifest=JSON.parse(read("./manifest.json"));
const source=read("./Seed2139.lean"), negative=read("./NegativeCheck.lean");
for(const [name,text] of [["Seed2139",source],["NegativeCheck",negative]]){
  if(sha(text)!==manifest.modules.find(row=>row.name===name).sha256)throw Error(name+" source identity differs");
}
const match=source.match(/def root : Board := ⟨(\d+), (0x[\da-f]+)⟩/);
const n=Number(match[1]),bits=BigInt(match[2]);
const root=Array.from({length:n},(_,v)=>Number((bits>>BigInt(22*v))&((1n<<BigInt(n))-1n)));
const edges=Array.from(negative.match(/def edges : List \(Nat × Nat\) := \[([^\n]+)\]/)[1].matchAll(/\((\d+), (\d+)\)/g),m=>[Number(m[1]),Number(m[2])]);
if(edges.length!==13)throw Error("unsigned negative diagram");
const pivots=BigInt(source.match(/then (0x[\da-f]+) else 0/)[1]);

function replayCompact(root,excluded,pivots,nodeBound) {
 const rows=[],tape=[];let cursor=0;
 function count(v){v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return (v+(v>>>4)&0xf0f0f0f)*0x1010101>>>24;}
 function edge(g,u,v){const b=g.slice();if(v===b.length)b.push(0);b[u]|=1<<v;b[v]|=1<<u;return b;}
 function prune(g,u,targets,past=null,depths=[3,7,15]){
   function dfs(v,used,left){let choices=g[v]&~used;if(v===u&&past!==null)choices&=past;
     if(left===1){targets&=~choices;return;}while(choices&&targets){const bit=choices&-choices;choices^=bit;dfs(31-Math.clz32(bit),used|bit,left-1);}}
   for(const d of depths)if(targets)dfs(u,1<<u,d);return targets;
 }
 function analyze(g,pivot,dep=[3,7,15]){
   const degrees=g.map(count),high=degrees.reduce((m,d,i)=>m|(d>=4?1<<i:0),0),need=(pivot<2?2:3)-degrees[pivot];let initial=0;
   for(let t=2;t<g.length;t++)if(t!==pivot&&!(g[pivot]&(1<<t))&&!(degrees[t]>=3&&(g[t]&(3|high))))initial|=1<<t;
   const available=prune(g,pivot,initial,null,dep);return {need,available,minimum:Math.max(0,need-count(available))};
 }
 function visit(g,depth){const pos=rows.length;rows.push({g,depth});if(pos>=nodeBound)throw Error("tree exceeds the declared node count");
   if(excluded.every(([i,j])=>g[i]&(1<<j))){tape.push(23);return;}
   const degrees=g.map(count),high=degrees.reduce((m,d,i)=>m|(d>=4?1<<i:0),0);
   if(g.some((row,i)=>degrees[i]>=4&&(row&high))){tape.push(22);return;}
   const eligible=degrees.map((d,i)=>d<(i<2?2:3)?i:-1).filter(v=>v>=0);
   if(!eligible.length)throw Error("unclosed");
   const n=eligible.length===1?0:32-Math.clz32(eligible.length-1);
   const rank=Number((pivots>>BigInt(cursor))&((1n<<BigInt(n))-1n));cursor+=n;
   const u=eligible[rank];if(u===undefined)throw Error("pivot out of range");tape.push(u);
   const {need,available}=analyze(g,u);const groups=[],by=new Map();
   for(let i=2;i<g.length;i++)if(available&(1<<i)){if(!by.has(g[i])){const group=[];groups.push(group);by.set(g[i],group);}by.get(g[i]).push(i);}
   function choose(index,old,left){if(index<groups.length){for(let k=0;k<=Math.min(left,groups[index].length);k++)choose(index+1,old.concat(groups[index].slice(0,k)),left-k);return;}
     if(g.length+left>21)return;let next=g,past=0;for(const v of old){if(past&&!prune(next,u,1<<v,past))return;next=edge(next,u,v);past|=1<<v;}
     for(let k=0;k<left;k++)next=edge(next,u,next.length);visit(next,depth+1);}
   choose(0,[],need);
 }
 visit(root,1);return {rows,tape,cursor};
}

const result=replayCompact(root,edges,pivots,manifest.numerical.nodes);
const measured={nodes:result.rows.length,depth:Math.max(...result.rows.map(x=>x.depth)),
  negative:result.tape.filter(x=>x===23).length,high:result.tape.filter(x=>x===22).length,
  pivotBits:result.cursor,tape_sha256:sha(result.tape.join(","))};
const expected=manifest.numerical;
if(measured.nodes!==expected.nodes||measured.depth!==expected.maxDepth||
   measured.negative!==expected.negativeClosures||measured.high!==expected.adjacentHigh||
   measured.pivotBits!==expected.pivotBit||measured.tape_sha256!==expected.tape_sha256)
  throw Error("the independent exhaustive search differs from the registered certificate");
console.log(JSON.stringify(measured,null,2));

export const verifiedBoards = result.rows;
