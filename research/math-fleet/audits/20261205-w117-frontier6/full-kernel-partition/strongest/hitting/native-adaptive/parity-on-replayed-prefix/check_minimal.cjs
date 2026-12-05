'use strict';
const fs = require('node:fs'), path = require('node:path');
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n)));
const positive=read('smaller-all-red.json').positive_patterns, data=read('minimal-obstructions.json');
const rows=function pureRows(n){const a=[];for(let d=1;2*d<n;d++)for(let s=1;s+2*d<=n;s++)a.push([-s,-s-d,-s-2*d]);for(let d=1;16*d<n;d++)for(let s=1;s+16*d<=n;s++)a.push(Array.from({length:17},(_,i)=>s+i*d));return a};
for (const m of data.models) {
  const z=new Set(m.model_red);if (z.size!==m.model_red.length||![...z].every(x=>x>=1&&x<=m.length)||!m.required_red.every(x=>z.has(x))||!rows(m.length).every(c=>c.some(x=>z.has(Math.abs(x))===(x>0)))) throw Error('invalid coloring');
}
for (const q of data.classification) {
  const models=data.models.filter(m=>m.length===q.length).map(m=>new Set(m.model_red));
  const exclusions=positive.filter(p=>p.length===q.length);let yes=0,no=0;
  for(let mask=0;mask<2**q.positions.length;mask++) {
    const z=q.positions.filter((_,i)=>mask>>i&1);
    const hits=models.some(m=>z.every(x=>m.has(x))), fails=exclusions.some(p=>p.red.every(x=>z.includes(x)));
    if(hits===fails)throw Error('inconsistent or missing subset classification');if(hits)yes++;else no++;
  }
  if(yes!==q.extendible||no!==q.nonextendible)throw Error('count');console.log(q.length,yes,no);
}
