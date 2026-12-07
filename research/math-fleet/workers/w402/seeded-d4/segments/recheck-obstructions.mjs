import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {verifiedBoards as boards} from "../forbidden/independent.mjs";
const original=JSON.parse(readFileSync(new URL("./arithmetic-obstructions.json",import.meta.url),"utf8"));
const partition=JSON.parse(readFileSync(new URL("../../checker/compact-marked-partitions.json",import.meta.url),"utf8"));
const sha=text=>createHash("sha256").update(text).digest("hex");
 function count(v){v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return (v+(v>>>4)&0xf0f0f0f)*0x1010101>>>24;}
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

function freshDemand(rows,analyze,options) {
 function pop(x){let s=0;while(x){x&=x-1;s++;}return s;}
 const byPos=[], histogram={}, nrows=rows.length;
 for(let i=0;i<nrows;i++){
   const g=rows[i].g,n=g.length,room=21-n,demands=[];
   if(room<options.minRoom||room>options.maxRoom){byPos.push(null);continue;}
   for(let u=0;u<n;u++)if(pop(g[u])<(u<2?2:3)){const a=analyze(g,u,options.target);
      if(a.minimum>0)demands.push([u,a.minimum]);}
   const paths=new Map();
   function witness(s,t){const k=s*n+t;if(paths.has(k))return paths.get(k);
     const walk=(u,seen,depth,word)=>{if(depth===0)return u===t?word:null;
       let choices=g[u]&~seen;while(choices){const b=choices&-choices;choices^=b;const v=31-Math.clz32(b);
         if((v===t)!==(depth===1))continue;const path=walk(v,seen|b,depth-1,word.concat(v));if(path)return path;}return null;};
     for(const len of options.conflicts){const p=walk(s,1<<s,len,[s]);if(p){paths.set(k,p);return p;}}
     paths.set(k,null);return null;}
   let best=[],value=0;
   function choose(start,chosen,weight){if(weight>value){best=chosen;value=weight;}
     if(value>room)return;
     for(let j=start;j<demands.length;j++){
       const [v,w]=demands[j];if(chosen.every(([u])=>witness(u,v)))choose(j+1,chosen.concat([[v,w]]),weight+w);
       if(value>room)return;
     }}
   choose(0,[],0);
   const hit=value>room;
   if(hit){const cert={room,demands:best,pairs:best.flatMap(([u],j)=>best.slice(j+1).map(([v])=>witness(u,v)))};byPos.push(cert);
     const key=String(best.length);histogram[key]=(histogram[key]||0)+1;}
   else byPos.push(null);
 }
 let retained=0,closed=0,avoided=0,largest=0;const used=[];
 for(let p=0;p<nrows;){retained++;if(byPos[p]){let end=p+1;while(end<nrows&&rows[end].depth>rows[p].depth)end++;
   closed++;avoided+=end-p-1;largest=Math.max(largest,end-p);used.push(p);p=end;
 }else p++;}
 return {retained,closed,avoided,largest,histogram,used,byPos};
}
function propagate(initial,negative,options) {
 const max=21,allMask=(1<<max)-1,g=initial.slice(),original=g.length;
 while(g.length<max)g.push(0);
 const proof=[], metrics={visits:0,checks:0,forced:0,rejected:0},degree=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
 function around(start,targets){
   function walk(u,used,left){
     if(left===1){targets&=~(g[u]&~used);return;}
     let cand=g[u]&~used;
     while(cand&&targets){metrics.visits++;const b=cand&-cand;cand^=b;walk(31-Math.clz32(b),used|b,left-1);}
   }
   for(const d of options.lengths)if(targets&&g[start])walk(start,1<<start,d);return targets;
 }
 function status(state,reason){return {state,reason,metrics,proof};}
 for(let round=0;round<=options.limit;round++){
   const deg=g.map(degree),high=deg.reduce((h,d,u)=>h|(d>=4?1<<u:0),0),
     active=deg.reduce((m,d,u)=>m|(u<original||d?1<<u:0),0);
   if(deg[0]>2||deg[1]>2||g.some((r,u)=>deg[u]>=4&&(r&(high|3))))return status("closed","upper");
   if(negative.some(es=>es.every(([u,v])=>g[u]&(1<<v))))return status("closed","negative");
   const saturated=deg.reduce((m,d,u)=>m|((u<2?d>=2:d>=3&&(g[u]&(3|high)))?1<<u:0),0);
   let next=null;
   for(let u=0;u<max;u++)if((active&(1<<u))&&deg[u]<(u<2?2:3)){
     const min=(u<2?2:3)-deg[u],possible=(allMask&~(saturated|g[u]|(1<<u))),q=around(u,possible);
     metrics.checks++;const count=degree(q);
     if(count<min){proof.push([u,min,q]);return status("closed","shortage");}
     if(count===min&&next===null){const b=q&-q;next=[u,31-Math.clz32(b),min,q];}
   }
   if(next===null)return status("open","fixed");
   if(round===options.limit)return status("bounded","step limit");
   const [u,v]=next;proof.push(next);g[u]|=1<<v;g[v]|=1<<u;metrics.forced++;
 }
 throw new Error("unreachable");
}
function localKernel(graph, excluded, counts) {
 const n=graph.length,mask=(1<<n)-1;
 function pop(x){let k=0;while(x){x&=x-1;k++}return k;}
 const degrees=graph.map(pop),high=degrees.reduce((m,d,i)=>m|(d>=4?1<<i:0),0);
 const terminal=excluded.every(([u,v])=>graph[u]&(1<<v))?23:graph.some((row,i)=>degrees[i]>=4&&(row&high))?22:-1;
 const missing=degrees.flatMap((d,i)=>d<(i<2?2:3)?[i]:[]);
 function prune(g,u,targets,past){
   function visit(v,used,left){counts.visits++;let available=g[v]&~used;if(v===u&&past!==null)available&=past;
     if(left===1){targets&=~available;return}
     while(available&&targets){const bit=1<<(31-Math.clz32(available));available^=bit;
       visit(31-Math.clz32(bit),used|bit,left-1);}
   }
   for(const length of [3,7,15])if(targets&&g.length>length)visit(u,1<<u,length);
   return targets;
 }
 function add(g,u,v){const out=g.slice();if(v===out.length)out.push(0);out[u]|=1<<v;out[v]|=1<<u;return out;}
 function children(u,limit=Infinity){
   counts.splits++;
   const need=(u<2?2:3)-degrees[u];
   if(need<=0||u>=2&&(degrees[0]<2||degrees[1]<2))return null;
   let candidates=mask&~(3|1<<u|graph[u]);
   for(let v=2;v<n;v++)if(degrees[v]>=3&&(graph[v]&(3|high)))candidates&=~(1<<v);
   const available=prune(graph,u,candidates,null);
   if(need>pop(available)+21-n)return [];
   const groups=[],by=new Map();
   for(let v=2;v<n;v++)if(available&(1<<v)){
     if(!by.has(graph[v])){const group=[];by.set(graph[v],group);groups.push(group);}
     by.get(graph[v]).push(v);
   }
   const results=[];
   function choose(i,old,left){
     if(results.length>=limit)return;
     if(i<groups.length){
       for(let k=0;k<=Math.min(left,groups[i].length);k++)choose(i+1,old.concat(groups[i].slice(0,k)),left-k);
       return;
     }
     if(n+left>21)return;
     let g=graph,past=0;
     for(const v of old){if(past&&!prune(g,u,1<<v,past))return;g=add(g,u,v);past|=1<<v;}
     for(let k=0;k<left;k++)g=add(g,u,g.length);
     results.push(g);
   }
   choose(0,[],need);
   return results;
 }
 return {terminal,missing,children};
}
function pilot(pattern,forbidden,distance,limit,checkDistance,tie) {
 const makeGraph=pattern=>{const g=Array(pattern.order).fill(0);for(const [u,v] of pattern.edges){g[u]|=1<<v;g[v]|=1<<u;}return g;}, root=makeGraph(pattern);
 const metrics={visits:0,splits:0,positions:0,shortened:0,negative:0,high:0,empty:0,maximumDepth:0}, tape=[];
 const required=forbidden.map(p=>p.edges), impossible=[[0,0]];
 function distanceUnder(g,bound){let old=1,shell=1;for(let k=1;k<bound;k++){let next=0;while(shell){const bit=shell&-shell;shell^=bit;next|=g[31-Math.clz32(bit)];}if(next&2)return k;shell=next&~old;old|=shell;}return null;}
 function visit(g,depth){
   if(metrics.positions>=limit)return false;metrics.positions++;metrics.maximumDepth=Math.max(metrics.maximumDepth,depth);
   const negative=required.findIndex(es=>es.every(([u,v])=>(g[u]||0)&1<<v));
   if(negative>=0){metrics.negative++;tape.push(23+negative);return true;}
   if(checkDistance&&distanceUnder(g,distance)){metrics.shortened++;tape.push(30);return true;}
   const scan=localKernel(g,impossible,metrics);
   if(scan.terminal===22){metrics.high++;tape.push(22);return true;}
   const possible=[];let cap=1e6;
   for(const p of scan.missing){
     const c=scan.children(p,cap+1);if(c===null)continue;
     if(c.length<=cap){possible.push({c,p});cap=c.length;}
     if(c.length===0)break;
   }
   if(!possible.length)throw new Error("No extendible deficient vertex");
   possible.sort((a,b)=>a.c.length-b.c.length||(tie===1?b.p-a.p:a.p-b.p));
   const best=possible[0];tape.push(best.p);if(!best.c.length)metrics.empty++;
   for(const child of best.c)if(!visit(child,depth+1))return false;return true;
 }
 const complete=visit(root,1);return {complete,metrics,tape,root,negatives:forbidden.map(p=>p.id)};
}
const negative=partition[4].patterns.find(p=>p.id===2467).edges;
if(boards.length!==original.boards)throw Error("original board list differs");
for(const row of original.fresh_conflict){
  const result=freshDemand(boards,analyze,{target:row.candidate_path_lengths,conflicts:row.conflict_path_lengths,minRoom:0,maxRoom:8});
  if(result.retained!==row.retained||result.closed!==row.closed||result.avoided!==row.saved||result.largest!==row.largest_closed_subtree)throw Error("fresh-conflict counts differ");
}
for(const row of original.forced_completions){
  let retained=0,closed=0,saved=0,largest=0;
  for(let i=0;i<boards.length;){
    retained++;
    const result=propagate(boards[i].g,[negative],{lengths:row.candidate_path_lengths,limit:18});
    let end=i+1;
    if(result.state==="closed"){
      while(end<boards.length&&boards[end].depth>boards[i].depth)end++;
      closed++;saved+=end-i-1;largest=Math.max(largest,end-i);
    }
    i=end;
  }
  if(retained!==row.retained||closed!==row.closed||saved!==row.saved||largest!==row.largest_closed_subtree)throw Error("forced-completion counts differ");
}
for(const row of original.distances){
  const pattern=partition[row.distance].patterns.find(p=>p.id===row.diagram);
  const checked=pilot(pattern,[],row.distance,3000,true,0);
  if(!checked.complete||checked.metrics.positions!==row.states||checked.metrics.shortened!==row.direct_shorter_paths||sha(checked.tape.join(","))!==row.search_pivot_tape_sha256)throw Error("positive distance-five diagram replay differs");
}
console.log(JSON.stringify(original,null,2));
