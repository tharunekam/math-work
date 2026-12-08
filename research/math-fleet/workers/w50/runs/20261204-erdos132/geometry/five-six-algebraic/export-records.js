'use strict';
const fs = require('fs');
const {sixRecordBank} = require('../five-intermediate-chords/six-observer-pencils.js');
const cover = require('../five-intermediate-chords/cover-6.json');
const [model, output] = process.argv.slice(2);
const B = sixRecordBank(cover.terminal[Number(model)]);
const pack = p => [...p].map(([i,c]) => [...B.K.unpack(i), c.toString()]);
const stream=fs.createWriteStream(output);
for(const [id,word] of B.records.entries()){
  const z=B.build(word);
  if(z.guards.some(p=>!p.size))continue;
  if(!z.r.size)throw Error('identically vanishing norm on feasible prefix '+id);
  stream.write(JSON.stringify({id,word,norm:pack(z.r),guards:z.guards.map(pack)})+'\n');
}
stream.end(); 
