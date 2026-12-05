#!/usr/bin/env node
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const [formulaFile, rosterFile, archive, sourceEngine, rankList] = process.argv.slice(2);
const {search, audit} = require(path.resolve(sourceEngine));
const sha = bytes => crypto.createHash('sha256').update(bytes).digest('hex');
const originalBytes = fs.readFileSync(formulaFile);
const rosterBytes = fs.readFileSync(rosterFile);
if (sha(originalBytes) !== '0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729') throw Error('wrong original formula');
if (sha(rosterBytes) !== '31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612') throw Error('wrong guard roster');
const rows = originalBytes.toString().trimEnd().split('\n').slice(1).map(line => line.trim().split(/\s+/).slice(0,-1).map(Number));
const guard = JSON.parse(rosterBytes)[1242];
for (const rank of rankList.split(',').map(Number)) {
  const profiles = JSON.parse(fs.readFileSync(path.join(archive, 'profiles-'+rank+'.json')));
  const lengths = []; const tapes = []; const result = [];
  for (let index = 0; index < profiles.length; index++) {
    const red = new Set(profiles[index]);
    const parity = Array.from({length:139}, (_,i) => 2*i+1).map(x => red.has(x) ? x : -x);
    const signed = [...new Set(guard.concat(parity))];
    if (signed.some(l=>signed.includes(-l))) throw Error('profile contradicts source guard');
    const found = search(rows, signed, 250000);
    if (found.capped || found.model !== null) {
      result.push({index,complete:false,model:found.model,capped:found.capped});
      lengths.push(0); continue;
    }
    const raw = Buffer.alloc(2 * found.used);
    for (let i=0;i<found.used;i++) raw.writeUInt16LE(found.words[i], 2*i);
    const checked = audit(rows, signed, raw);
    if (checked.nodes!==found.used || checked.conflicts!==found.conflicts || checked.open.length) throw Error('incomplete signed original tree');
    lengths.push(found.used); tapes.push(raw);
    result.push({index,complete:true,words:found.used,conflicts:found.conflicts,sha256:sha(raw)});
  }
  const combined = Buffer.concat(tapes);
  const header = {case:1242,rank,source_sha256:sha(originalBytes),roster_sha256:sha(rosterBytes),
    profiles,records:result,total_words:lengths.reduce((s,x)=>s+x,0),
    source_bundle_sha256:sha(combined),closed:result.filter(x=>x.complete).length,whole_H4_proved:false};
  fs.writeFileSync(path.join(archive,'original-extensions-'+rank+'.json'), JSON.stringify(header,null,2)+'\n');
  fs.writeFileSync(path.join(archive,'original-extensions-'+rank+'.u16'), combined);
  console.log('original-parity-extensions',rank,header.closed,'of',profiles.length,'original ordinals',header.total_words);
}