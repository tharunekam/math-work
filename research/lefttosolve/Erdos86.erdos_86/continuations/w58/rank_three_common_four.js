'use strict';
const assert = require('node:assert/strict');
const points=Array.from({length:16},(_,i)=>i);
const full=65535;
function pop(x){let s=0;while(x){s++;x&=x-1;}return s;}
function translated(mask,t){let a=0;for(const x of points)if((mask>>x)&1)a|=1<<(x^t);return a;}
const rows=[];
const flags=points.map(()=>new Uint16Array(65536));
for(let mask=0;mask<=full;mask++)if(pop(mask)===10){
  const periods=points.slice(1).filter(t=>translated(mask,t)===mask);
  if(!periods.length)continue;
  assert.equal(periods.length,1);rows.push(mask);
  for(const t of points)flags[t][mask]=mask&translated(mask,t);
}
assert.equal(rows.length,840);
const canonicalFirst=new Set();
for(let period=1;period<16;period++)for(let l=1;l<16;l++)if(!(pop(l&period)&1)){
  let mask=0;
  for(const x of points)if((pop(l&x)&1)||x===0||x===period)mask|=1<<x;
  canonicalFirst.add(mask);
}
assert.equal(canonicalFirst.size,105);
const normalized=Array.from(canonicalFirst).sort((a,b)=>a-b);
assert.deepEqual([...new Set(normalized.flatMap(a=>points.map(t=>translated(a,t))))].sort((a,b)=>a-b),rows);

function extend(choices,stats,assigned){
  stats.nodes++;
  stats.maximumAssigned=Math.max(stats.maximumAssigned,assigned);
  if(!choices.length)return true;
  const sorted=choices.slice().sort((a,b)=>a.options.length-b.options.length);
  const {axis,options}=sorted[0];
  for(const row of options){
    const remaining=[];
    let compatible=true;
    for(let k=1;k<sorted.length;k++){
      const next=sorted[k], direction=axis^next.axis, flag=flags[direction][row];
      const filtered=next.options.filter(b=>!(flag&flags[direction][b]));
      if(!filtered.length){compatible=false;break;}
      remaining.push({axis:next.axis,options:filtered});
    }
    if(compatible&&extend(remaining,stats,assigned+1))return true;
  }
  return false;
}

const maps=[];
for(const a of [1,2,3])for(const b of [1,2,3])if(a!==b){
  for(let c=4;c<16;c++)for(let d=4;d<16;d++)if((d>>2)!==(c>>2)){
    maps.push(points.map(x=>(x&1?a:0)^(x&2?b:0)^(x&4?c:0)^(x&8?d:0)));
  }
}
assert.equal(maps.length,576);
const seen=new Set(),mixed=[];
const quarter=full^15;
for(let mask=0;mask<=full;mask+=2){
  if(pop(mask)!==9||seen.has(mask))continue;
  let orbit=0;
  for(const map of maps){
    let image=0;for(const x of points)if((mask>>x)&1)image|=1<<map[x];
    if(!seen.has(image)){seen.add(image);orbit++;}
  }
  const selected=points.filter(x=>(mask>>x)&1);
  const choices=selected.map(axis=>({axis,options:rows.filter(a=>!(flags[axis][a]&quarter&translated(quarter,axis)))}));
  const stats={nodes:0,maximumAssigned:0};
  assert.equal(extend(choices,stats,1),false);
  mixed.push({mask,orbit,...stats});
}
assert.equal(seen.size,5005);
assert.equal(mixed.length,35);

function pureSearch(missing){
  const axes=points.filter(x=>!missing.includes(x));
  const [first,...rest]=axes,stats={nodes:0,maximumAssigned:0};
  for(const a of normalized){
    const choices=rest.map(axis=>({axis,options:rows.filter(b=>!(flags[axis^first][a]&flags[axis^first][b]))}));
    assert.equal(extend(choices,stats,1),false);
  }
  return {missing,firstRows:normalized.length,...stats};
}
const pure=[[0,1,2,3,4],[0,1,2,4,8]].map(pureSearch);
const syndrome=[0xcd,0xa7,0xf4,0x9e,0xd3,0xb9,0xea,0x7f], labels=[0,1,2,3,4,5,6,7,8,8];
const tenRows=labels.map((axis,i)=>{
  let a=0;
  for(const u of points){
    const old=(u&7)^((u>>3)?axis:0);
    const value=i<8?((syndrome[old]>>(old^axis))&1):((u>>3)^(i===9?1:0));
    if(value)a|=1<<u;
  }
  return a;
});
for(let i=0;i<10;i++){
  assert.ok(points.slice(1).some(t=>translated(tenRows[i],t)===tenRows[i]));
  for(let j=0;j<i;j++){
    const t=labels[i]^labels[j];
    assert.equal(tenRows[i]&translated(tenRows[i],t)&tenRows[j]&translated(tenRows[j],t),0);
  }
}
const sizes=tenRows.map(pop);
assert.deepEqual(sizes,[14,10,10,10,10,10,10,10,8,8]);
assert.equal(sizes.reduce((s,z)=>s+z,0)*32,3200);
console.log(JSON.stringify({rowMasks:rows.length,normalizedRows:normalized.length,
    mixedLabelSets:seen.size,mixed,mixedNodes:mixed.reduce((s,g)=>s+g.nodes,0),pure,
    tenCube:{labels,rowMasks:tenRows,sizes,edges:3200}},null,2));
