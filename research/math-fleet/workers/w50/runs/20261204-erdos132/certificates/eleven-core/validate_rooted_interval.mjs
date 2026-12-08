import fs from 'node:fs';
import {createHash} from 'node:crypto';

function validateRootInterval(data, transcript, first, last) {
  if (!Number.isSafeInteger(first) || !Number.isSafeInteger(last) || first > last)
    throw Error("invalid requested root interval");
  const wanted = new Map(data.roots.filter(r => first <= r.model && r.model <= last).map(r => [r.model, r]));
  if (wanted.size !== last-first+1 || data.roots.length !== 165 || new Set(data.roots.map(r=>r.model)).size !== 165)
    throw Error("published catalogue does not match the complete interval");
  const seen = new Set(), results = [];
  let pending = null;
  for (const line of transcript.trim().split(/\r?\n/)) {
    const start = /^root (\d+) size (\d+) stars (\d+)$/.exec(line);
    if (start) {
      const [id,n,stars] = start.slice(1).map(Number);
      const ref = wanted.get(id);
      if (pending || seen.has(id) || !ref || ref.n !== n || ref.stars !== stars || ref.survivors !== 0)
        throw Error("unexpected, repeated or inconsistent root header: "+line);
      pending = {id,n,stars};
      continue;
    }
    const end = /^result (\d+) stars (\d+) pairs (\d+) nodes ((?:\d+ )*\d+) survivors (\d+)$/.exec(line);
    if (!end || !pending) throw Error("unrecognized native line or missing root header: "+line);
    const [id,stars,pairs] = end.slice(1,4).map(Number);
    const nodes = end[4].split(" ").map(Number), survivors = Number(end[5]);
    if (id !== pending.id || stars !== pending.stars || nodes.length !== 12-pending.n ||
        nodes[0] !== 1 || ![pairs,survivors,...nodes].every(Number.isSafeInteger))
      throw Error("inconsistent result for "+id);
    if (survivors !== 0) throw Error("positive native survivor count for "+id+": "+survivors);
    if (seen.has(id)) throw Error("duplicate native result: "+id);
    seen.add(id); results.push({id,n:pending.n,stars,pairs,nodes,survivors}); pending=null;
  }
  if (pending || seen.size !== wanted.size || [...wanted.keys()].some(id=>!seen.has(id)))
    throw Error("missing native root results");
  return {first,last,roots_seen:seen.size,survivors:0,results};
}

const [bank,reference,log,first,last] = process.argv.slice(2);
const raw = fs.readFileSync(bank);
const data=JSON.parse(fs.readFileSync(reference,'utf8'));
const blob=createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');
if(blob!==data.catalogue_blob)throw Error('wrong model catalogue blob '+blob);
const rows=new Map(raw.toString('utf8').trim().split(/\r?\n/).map(s=>s.trim().split(/\s+/)).filter(r=>r[1]==='K').map(r=>[+r[0],r]));
for(const ref of data.roots){const row=rows.get(ref.model);if(!row||+row[2]!==ref.n||row[3]!==ref.word)throw Error('wrong published root '+ref.model);}
const text=fs.readFileSync(log,'utf8');
console.log(JSON.stringify({...validateRootInterval(data,text,+first,+last),catalogue_blob:blob,transcript_sha256:createHash('sha256').update(text).digest('hex')},null,2));
