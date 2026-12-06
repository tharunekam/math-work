import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
function chromaticSpectrum(edges, masks) {
 function color(mask, limit, all) {
    const c=Array(16).fill(-1);let count=0,example=null;
    const vertices=Array.from({length:16},(_,i)=>i).filter(x=>mask>>x&1);
    const incident=Array.from({length:16},()=>[]);
    for(const [u,v] of edges)if((mask>>u&1)&&(mask>>v&1)){incident[u].push(v);incident[v].push(u)}
    function go(i) {
      if(!all&&example) return;
      if(i===vertices.length){count++;example=c.slice();return}
      const u=vertices[i];
      for(let k=0;k<limit;k++)if(incident[u].every(v=>c[v]!==k)){c[u]=k;go(i+1);c[u]=-1;}
    }
    go(0);return {count,example};
 }
 const four=color(65535,4,false).example,yes=[];
 if(!four||edges.some(([i,j])=>four[i]===four[j]))throw Error("four-colouring");
 for(const m of masks){const z=color(m,3,true);if(z.count)yes.push({mask:m,count:z.count,example:z.example})}
 return {four_colors_original:four,three_colorable:yes,without_any_three_coloring:masks.length-yes.length};
}
const gen=chromaticSpectrum(read('./both-representatives.json').registered_edges,read('./original-support-deletions.json').residual);
assert.deepEqual(gen,read('./deletion-chromatic-barrier.json'));
const outer=[-1,2,0,1,0,1,1,0];
for(let t=1;t<6;t++){assert.notEqual(outer[t],t%3);if(t<5)assert.notEqual(outer[t],outer[t+1]);assert.notEqual(outer[t],outer[6+t%2]);}
assert.notEqual(outer[6],outer[7]);
console.log(JSON.stringify({three_colorable:gen.three_colorable.length,four_chromatic:gen.without_any_three_coloring}));
