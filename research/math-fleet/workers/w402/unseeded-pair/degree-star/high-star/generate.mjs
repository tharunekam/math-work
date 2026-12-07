import {readFileSync,writeFileSync} from 'node:fs';
import {compactStream} from './compact.mjs';
import {shapeOf,findPositiveImage} from './graph-images.mjs';
import {verifyRoot} from '../replay-uncompressed.mjs';
import {encodeCertificate} from './encode.mjs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const record=JSON.parse(read('./independent.json'));const tape=Uint8Array.from(record.chunks.map(k=>read('../'+k.source).trimEnd()).join(''),c=>parseInt(c,36));
const skipVerify=(function verifyRoot(root,advice,cap,subcubic,visitBoard={}) {
 const depthHistogram=[],orders=[],decisions={splits:0,dead:0,high:0,paths:0};let position=0,maximum=0;
 function count(v){v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return (v+(v>>>4)&0xf0f0f0f)*0x1010101>>>24;}
 function edge(g,u,v){const b=g.slice();if(v===b.length)b.push(0);b[u]|=1<<v;b[v]|=1<<u;return b;}
 function prune(g,u,targets,past=null,depths=[3,7,15]){
   function dfs(v,used,left){decisions.paths++;let choices=g[v]&~used;if(v===u&&past!==null)choices&=past;
     if(left===1){targets&=~choices;return;}while(choices&&targets){const bit=choices&-choices;choices^=bit;dfs(31-Math.clz32(bit),used|bit,left-1);}}
   for(const d of depths)if(targets)dfs(u,1<<u,d);return targets;
 }
 function analyze(g,pivot,dep=[3,7,15]){
   const degrees=g.map(count),high=degrees.reduce((m,d,i)=>m|(d>=4?1<<i:0),0),need=(pivot<2?2:3)-degrees[pivot];let initial=0;
   for(let t=2;t<g.length;t++)if(t!==pivot&&!(g[pivot]&(1<<t))&&!(degrees[t]>=3&&(subcubic||(g[t]&(3|high)))))initial|=1<<t;
   const available=prune(g,pivot,initial,null,dep);return {need,available,minimum:Math.max(0,need-count(available))};
 }
 function visit(g,depth){const pos=position++; const jump=visitBoard.skip?.(pos,g,depth);if(jump!==undefined){position=jump;return;}visitBoard.start?.(pos,g); if(pos>=advice.length)throw Error("tree exceeds advice");depthHistogram[depth]=(depthHistogram[depth]||0)+1;orders[g.length]=(orders[g.length]||0)+1;maximum=Math.max(maximum,depth);
   const degrees=g.map(count),high=degrees.reduce((m,d,i)=>m|(d>=4?1<<i:0),0);
   if(g.some((row,i)=>degrees[i]>=4&&(row&high))){if(advice[pos]!==22)throw Error("wrong high-degree closure");decisions.high++;visitBoard.end?.(pos,position,22);return;}
   if(advice[pos]===23){if(!((g[0]|g[1])&high))throw Error("invalid marked neighbor closure");decisions.nearHigh=(decisions.nearHigh||0)+1;visitBoard.end?.(pos,position,23);return;}
   const eligible=degrees.map((d,i)=>d<(i<2?2:3)?i:-1).filter(v=>v>=0);
   if(!eligible.length)throw Error("unclosed");
   const u=advice[pos];if(!eligible.includes(u))throw Error("unavailable pivot");if(u>=2&&(degrees[0]<2||degrees[1]<2))throw Error("ordinary pivot before marks are filled");let children=0;
   const {need,available}=analyze(g,u);const groups=[],by=new Map();
   for(let i=2;i<g.length;i++)if(available&(1<<i)){if(!by.has(g[i])){const group=[];groups.push(group);by.set(g[i],group);}by.get(g[i]).push(i);}
   function choose(index,old,left){if(index<groups.length){for(let k=0;k<=Math.min(left,groups[index].length);k++)choose(index+1,old.concat(groups[index].slice(0,k)),left-k);return;}
     if(g.length+left>cap)return;let next=g,past=0;for(const v of old){if(past&&!prune(next,u,1<<v,past))return;next=edge(next,u,v);past|=1<<v;}
     for(let k=0;k<left;k++)next=edge(next,u,next.length);children++;visit(next,depth+1);}
   choose(0,[],need);if(children)decisions.splits++;else decisions.dead++;visitBoard.end?.(pos,position,u);
 }
 visit(root,1);if(position!==advice.length)throw Error("trailing decisions");return {position,maximum,depthHistogram,orders,decisions};
}
);
const r=compactStream(record.stem,tape,21,verifyRoot,skipVerify,shapeOf,findPositiveImage,{"minimum":2,"maxSize":19,"probes":260,"fuel":400});
const data=encodeCertificate('noncomputable def longMask : Nat := 0x'+'f'.repeat(Math.ceil(r.trace.n/4)),r.trace,r.selected,shapeOf);
const actual=data.lean.replaceAll('W402.MemoData','W402.StarData');if(actual!==read('../StarData.lean'))throw Error('reconstruction differs');
console.log(JSON.stringify({meta:data.meta,selection:r.stats}));
