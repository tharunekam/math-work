'use strict';
const fs=require('fs');
const m=Number(process.argv[2]),B=require('../five-intermediate-chords/six-observer-pencils.js').sixRecordBank(require('../five-intermediate-chords/cover-6.json').terminal[m]),
bank=require('./factors-'+m+'.json').factors,threshold=[10,6][m],indices=(process.argv.includes('--vertical')?bank.map((r,i)=>i).filter(i=>bank[i].poly.every(t=>t[1]===0)):require('./orbits-'+m+'.json').orbits.map(([i])=>i)).filter(i=>bank[i].ids.length>=threshold);
const ids=[...new Set(indices.flatMap(i=>bank[i].ids))],pack=t=>[...t].map(([k,c])=>[...B.K.unpack(k),c.toString()]),datum={indices,pins:B.pins,old:B.K.D.map(pack),coordinates:{}};
for(const id of ids)datum.coordinates[id]=B.build(B.records[id]).coord.map(pack);
fs.writeFileSync(process.argv[3],JSON.stringify(datum)+'\n');
