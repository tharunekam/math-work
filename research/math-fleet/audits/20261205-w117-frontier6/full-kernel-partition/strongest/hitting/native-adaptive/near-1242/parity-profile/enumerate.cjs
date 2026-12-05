#!/usr/bin/env node
'use strict';
const fs = require('node:fs'),path = require('node:path'),crypto = require('node:crypto');
const [formulaFile, rosterFile, out, rankText, capText, switchText] = process.argv.slice(2);
const rank=Number(rankText),budget=Number(capText);
if(!Number.isSafeInteger(rank)||rank<1||!Number.isSafeInteger(budget)||budget<=0)throw Error('rank and node limit required');
const bytes=fs.readFileSync(formulaFile),rosterBytes=fs.readFileSync(rosterFile),sha=b=>crypto.createHash('sha256').update(b).digest('hex');
if(sha(bytes)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||sha(rosterBytes)!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612')throw Error('source');
const rows=bytes.toString().trimEnd().split('\n').slice(1).map(line=>line.trim().split(/\s+/).slice(0,-1).map(Number)),g=JSON.parse(rosterBytes)[1242];
const watcher=function watched(rows){const n=278,w=Array.from({length:557},()=>[]),a=new Int16Array(rows.length),b=new Int16Array(rows.length),sing=[];for(let i=0;i<rows.length;i++){if(rows[i].length===1){sing.push(i);continue}a[i]=0;b[i]=1;w[n+rows[i][0]].push(i);w[n+rows[i][1]].push(i)}return function test(guard,hints=false){const st=new Int8Array(279),q=[],proof=[];let conflict=false;function set(l,id){const v=Math.abs(l),sign=Math.sign(l);if(st[v]===sign)return true;if(hints&&id>0)proof.push(id);if(st[v]===-sign){conflict=true;return false}st[v]=sign;q.push(l);return true}for(const l of guard)if(!set(l,0))break;for(const i of sing)if(!conflict&&!set(rows[i][0],i+1))break;for(let h=0;h<q.length&&!conflict;h++){const f=-q[h],list=w[n+f];for(let j=0;j<list.length;){const i=list[j],r=rows[i],swap=r[b[i]]===f,other=swap?a[i]:b[i],l=r[other];if(st[Math.abs(l)]*Math.sign(l)===1){j++;continue}let k=0;while(k<r.length&&(k===other||st[Math.abs(r[k])]*Math.sign(r[k])===-1))k++;if(k<r.length){if(swap)b[i]=k;else a[i]=k;w[n+r[k]].push(i);list[j]=list[list.length-1];list.pop();continue}if(!set(l,i+1))break;j++}}return{st,q,conflict,proof}}};const rankParity=function rankParity(projectedRows, priorFacts, targetRed, nodeLimit, options = {}) {
  const cellCount = 139;
  // Reverse the odd-DIMACS half so the long forced-blue tail is examined first.
  const local = literal => cellCount - 1 - (Math.abs(literal) - 1) / 2;
  const prescribedBlue = new Uint8Array(cellCount);
  for (const literal of priorFacts) {
    if (literal < 0 && Math.abs(literal) % 2 === 1) prescribedBlue[local(literal)] = 1;
  }
  const prescribedRed = priorFacts.filter(l => l > 0 && l % 2 === 1).map(local);
  const required = [...new Set(prescribedRed)].sort((a, b) => a - b);
  const ascending = (a, b) => a - b;
  const positive = projectedRows.filter(r => r.row[0] > 0).map(r => r.row.map(local).sort(ascending));
  positive.push(...required.map(x => [x]));
  const negative = projectedRows.filter(r => r.row[0] < 0).map(r => r.row.map(local).sort(ascending));
  const membership = Array.from({length: cellCount}, () => []);
  const last = new Int16Array(positive.length);
  const due = new Int16Array(cellCount + 1);
  const hits = new Int16Array(positive.length);
  let missing = positive.length;
  for (let i = 0; i < positive.length; i++) {
    for (const x of positive[i]) membership[x].push(i);
    last[i] = positive[i][positive[i].length - 1];
    due[last[i]]++;
  }
  const pairExclusions = Array.from({length: cellCount}, () => []);
  const tripleExclusions = Array.from({length: cellCount * cellCount}, () => []);
  for (const row of negative) {
    if (row.length === 2) pairExclusions[row[0]].push(row[1]);
    else if (row.length === 3) tripleExclusions[row[0] * cellCount + row[1]].push(row[2]);
    else throw Error('unexpected projected negative clause width');
  }
  const blocked = new Int16Array(cellCount);
  const chosen = new Int16Array(targetRed);
  const profiles = [];
  let nodes = 0;
  let stopped = false;
  // Every 17 consecutive cells contain a red. Concatenated disjoint windows
  // give the other entries. The strength at width 69 is separately kernel-proved.
  const bounds = [[1,17], [2,34], [3,51], [4,68]];
  if (options.window69) bounds.push([5,69], [6,86], [7,103], [8,120]);

  function visit(previous, rank, firstDue, requiredIndex) {
    if (stopped) return;
    if (++nodes > nodeLimit) {
      stopped = true;
      return;
    }
    if (rank === targetRed) {
      if (missing === 0 && requiredIndex === required.length) {
        profiles.push(Array.from(chosen, x => 2 * (138 - x) + 1).sort(ascending));
      }
      return;
    }
    while (firstDue < cellCount && due[firstDue] === 0) firstDue++;
    let low = Math.max(previous + 1, cellCount - 17 * (targetRed - rank));
    let high = Math.min(cellCount - 1, previous + 17, firstDue);
    if (requiredIndex < required.length) high = Math.min(high, required[requiredIndex]);
    for (const [reds, width] of bounds) {
      const earlier = rank - reds;
      if (earlier >= -1) high = Math.min(high, (earlier === -1 ? -1 : chosen[earlier]) + width);
      if (targetRed - rank === reds) low = Math.max(low, cellCount - width);
    }
    for (let x = low; x <= high && !stopped; x++) {
      if (prescribedBlue[x] || blocked[x]) continue;
      for (const row of membership[x]) {
        if (!hits[row]++) { due[last[row]]--; missing--; }
      }
      for (const next of pairExclusions[x]) blocked[next]++;
      for (let i = 0; i < rank; i++) {
        for (const next of tripleExclusions[chosen[i] * cellCount + x]) blocked[next]++;
      }
      chosen[rank] = x;
      visit(x, rank + 1, firstDue, requiredIndex + Number(x === required[requiredIndex]));
      for (const row of membership[x]) {
        if (!--hits[row]) { due[last[row]]++; missing++; }
      }
      for (const next of pairExclusions[x]) blocked[next]--;
      for (let i = 0; i < rank; i++) {
        for (const next of tripleExclusions[chosen[i] * cellCount + x]) blocked[next]--;
      }
    }
  }
  visit(-1, 0, 0, 0);
  return {count: targetRed, maxNodes: nodeLimit, nodes, models: profiles.length,
          stopped, keep: profiles, window69: Boolean(options.window69)};
};
const propagate=watcher(rows),test=propagate(g.concat(207),true);if(!test.conflict)throw Error('invalid failed red207');
const root=propagate(g.concat(-207),true);if(root.conflict)throw Error('unexpected unguarded source conflict');
const sliced=[];for(let i=0;i<rows.length;i++){if(rows[i].some(l=>root.st[Math.abs(l)]===Math.sign(l)))continue;
  const rest=rows[i].filter(l=>!root.st[Math.abs(l)]);
  if(rest.length&&rest.every(l=>Math.abs(l)%2===1))sliced.push({id:i+1,row:rest});
}
const result=rankParity(sliced,root.q,rank,budget,{window69:switchText!=='--bare'});
function verify(words){const r=new Set(words);if(r.size!==rank||r.has(207))throw Error('profile');
  for(const p of root.q){if(Math.abs(p)%2===1&&r.has(Math.abs(p))!==(p>0))throw Error('fixed parity literal')}
  for(const {row} of sliced)if(!row.some(l=>r.has(Math.abs(l))===(l>0)))throw Error('violated original projection');
  for(let start=0;start+68<139;start++){let n=0;for(let i=start;i<start+69;i++)if(r.has(2*i+1))n++;if(switchText!=='--bare'&&n<5)throw Error('window69')}}
for(const v of result.keep)verify(v);const records=result.keep;delete result.keep;
fs.mkdirSync(out,{recursive:true});fs.writeFileSync(path.join(out,'profiles-'+rank+'.json'),JSON.stringify(records)+'\n');
const data={source_sha256:sha(bytes),roster_sha256:sha(rosterBytes),guard:g,case:1242,projected_clause_count:sliced.length,parity:'positive odd DIMACS numbers among 1..277',extra_blue207_hints:test.proof,
  source_window69_receipt:'d149227a0c7966d5d5eee0a70040abe1a41abf85',lower_bound_name:'Green17Dyadic.original_parity_windows69',
  cardinality:result,profiles_sha256:sha(fs.readFileSync(path.join(out,'profiles-'+rank+'.json'))),direct_source_1242_proved:false};
fs.writeFileSync(path.join(out,'enumeration-'+rank+'.json'),JSON.stringify(data,null,2)+'\n');console.log(JSON.stringify(data));if(result.stopped)process.exitCode=3;
