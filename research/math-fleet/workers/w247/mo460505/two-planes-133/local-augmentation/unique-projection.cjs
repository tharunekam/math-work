#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const key=row=>row.slice().sort((a,b)=>a-b).join(',');
function triples(block){
  const choices=[];
  for(let i=0;i<6;i++) for(let j=0;j<i;j++) for(let k=0;k<j;k++)
    choices.push([block[i],block[j],block[k]]);
  return choices;
}
function search(rows,catalogue) {
  const old=new Set(catalogue.map(key)), added=rows.filter(row=>!old.has(key(row)));
  assert.equal(added.length,3);
  const owner=Array.from({length:67},()=>new Int16Array(67).fill(-1));
  for(let i=0;i<rows.length;i++) for(const x of rows[i]) for(const y of rows[i]) if(x!==y) {
    assert.equal(owner[x][y],-1); owner[x][y]=i;
  }
  const seen=new Set(), supports=[];
  const counts={seeds:0,nodes:0,large:0,noPair:0,noOption:0,closedSmall:0,complete:0};
  function extend(partial) {
    const signature=key(partial);
    if(seen.has(signature)) return;
    seen.add(signature); counts.nodes++;
    const chosen=new Set(partial);
    const hits=rows.map(r=>r.reduce((n,x)=>n+chosen.has(x),0));
    if(hits.some(n=>n>3)) { counts.large++; return; }
    const tested=new Set(); let best=null;
    for(let i=0;i<partial.length;i++) for(let j=0;j<i;j++) {
      const b=owner[partial[i]][partial[j]];
      if(b<0) { counts.noPair++; return; }
      if(hits[b]!==2 || tested.has(b)) continue;
      tested.add(b);
      if(partial.length===13) { counts.noOption++; return; }
      const options=rows[b].filter(x=>!chosen.has(x) && partial.every(y=>owner[x][y]>=0 && hits[owner[x][y]]<3));
      if(!options.length) { counts.noOption++; return; }
      if(best===null || options.length<best.length) best=options;
    }
    if(best) { for(const x of best) extend([...partial,x]); return; }
    if(partial.length===13) { counts.complete++; supports.push(signature); return; }
    counts.closedSmall++;
  }
  for(let i=0;i<3;i++) for(let j=0;j<i;j++)
    for(const a of triples(added[i])) for(const b of triples(added[j])) {
      counts.seeds++; extend([...new Set([...a,...b])]);
    }
  return {counts,supports};
}
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
const out=[];
for(const entry of read('minimum-repairs.json')) {
  const data=read('../design-'+entry.sourceDesign+'.json');
  const drop=new Set(entry.remove_from_displayed_to_reconstruct_catalogue.map(key));
  const catalogue=data.direction_blocks.filter(r=>!drop.has(key(r))).concat(entry.restore_into_displayed_to_reconstruct_catalogue);
  const variants=[];
  for(const v of entry.variants) {
    const rows=data.direction_blocks.filter((r,j)=>!v.remove_displayed_row_indices.includes(j)).concat(v.insert_rows);
    const check=search(rows,catalogue);
    assert.deepEqual(check.supports,[key(data.section)]);
    assert.equal(check.counts.closedSmall,0);
    variants.push(check);
  }
  out.push({sourceDesign:entry.sourceDesign,variants});
}
process.stdout.write(JSON.stringify(out,null,2)+'\n');
