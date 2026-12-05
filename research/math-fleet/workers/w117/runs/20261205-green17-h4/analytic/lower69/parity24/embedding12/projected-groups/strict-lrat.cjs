'use strict';
const fs = require('node:fs');
const path = require('node:path');
const readline = require('node:readline');
const { once } = require('node:events');
const crypto = require('node:crypto');
class PositiveReplay {
  constructor(rows, variables) {
    this.original = rows.length;
    this.db = [null, ...rows];
    this.compact = new Map();
    this.values = new Int8Array(variables + 1);
    this.tags = new Int32Array(variables + 1);
    this.epoch = 0;
  }
  decodeID(id) {
    const n = id <= this.original ? id : this.compact.get(id);
    if (!Number.isSafeInteger(n) || n < 1 || n >= this.db.length) throw Error('unavailable hint '+id);
    return n;
  }
  state(lit) {
    const v = Math.abs(lit);
    if (!Number.isSafeInteger(v) || v < 1 || v >= this.values.length) throw Error('literal outside CNF');
    return this.tags[v] === this.epoch ? this.values[v] * Math.sign(lit) : 0;
  }
  assume(lit) {
    if (this.state(lit) < 0) throw Error('contradictory assignment');
    const v = Math.abs(lit);
    this.tags[v] = this.epoch;
    this.values[v] = Math.sign(lit);
  }
  accept(rawID, clause, reasons) {
    if (rawID <= this.original || this.compact.has(rawID)) throw Error('duplicate derived ID');
    this.epoch++;
    const distinct = [...new Set(clause)];
    for (const l of distinct) this.assume(-l);
    const hints = reasons.map(h => this.decodeID(h));
    const actual = [];
    let closed = false;
    for (;;) {
      let moved = false;
      for (const id of hints) {
        let free = 0, skip = false;
        for (const l of this.db[id]) {
          const val = this.state(l);
          if (val === 1) { skip = true; break; }
          if (!val) {
            if (free && free !== l) { skip = true; break; }
            free = l;
          }
        }
        if (skip) continue;
        actual.push(id);
        if (!free) { closed = true; break; }
        this.assume(free);
        moved = true;
      }
      if (closed) break;
      if (!moved) throw Error('no positive RUP conflict for source ID '+rawID);
    }
    this.db.push(distinct);
    const id = this.db.length - 1;
    this.compact.set(rawID,id);
    return {id,c:distinct,h:actual};
  }
}
async function streamFile(name) {
  const h=crypto.createHash('sha256');
  for await (const bytes of fs.createReadStream(name)) h.update(bytes);
  return h.digest('hex');
}
function parseLearned(text) {
  const parts=text.trim().split(/\s+/);
  if (parts[0]==='c'||parts[0]==='d'||parts[1]==='d'||!parts[0]) return null;
  const values=parts.map(Number);
  if (values.some(v=>!Number.isSafeInteger(v)) || values.at(-1)!==0) throw Error('invalid LRAT record');
  const split=values.indexOf(0,1);
  if (split<1) throw Error('missing LRAT field separator');
  const h=values.slice(split+1,-1);
  if(h.some(x=>x<=0))throw Error('nonpositive antecedent in strict RUP stream');
  return {id:values[0],c:values.slice(1,split),h};
}
async function writeLine(stream,s){if(!stream.write(s))await once(stream,'drain')}
function lines(file){return readline.createInterface({input:fs.createReadStream(file),crlfDelay:Infinity})}
function render(row){return row.id+' '+row.c.join(' ')+' 0 '+row.h.join(' ')+' 0\n'}
async function run(cnf,certificate,directory) {
  fs.mkdirSync(directory,{recursive:true});
  const rows=[];let vars,expected;
  for await (const line of lines(cnf)) {
    const data=line.trim();if(!data||data[0]==='c')continue;
    if(data.startsWith('p cnf ')){[, ,vars,expected]=data.split(/\s+/).map((x,i)=>i>1?Number(x):x);continue}
    const x=data.split(/\s+/).map(Number);
    if(x.pop()!==0||x.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>vars))throw Error('bad input row');
    rows.push([...new Set(x)]);
  }
  if(rows.length!==expected)throw Error('wrong input row count');
  const raw=path.join(directory,'normalized.tmp'),writer=fs.createWriteStream(raw),rp=new PositiveReplay(rows,vars);
  const edges=[];let done=false;
  for await (const line of lines(certificate)) {
    const s=parseLearned(line);if(!s)continue;
    const q=rp.accept(s.id,s.c,s.h);
    await writeLine(writer,render(q));edges.push(Uint32Array.from(q.h));
    if(!q.c.length){done=true;break}
  }
  writer.end();await once(writer,'finish');
  if(!done)throw Error('the external solver produced no replayed empty clause');
  const used=new Uint8Array(edges.length);used[used.length-1]=1;
  for(let i=edges.length-1;i>=0;i--)if(used[i])for(const h of edges[i])if(h>expected)used[h-expected-1]=1;
  const name=path.join(directory,'strict.lrat'),output=fs.createWriteStream(name),ids=new Int32Array(edges.length);
  let total=0,hints=0;
  for await(const line of lines(raw)){
    const r=parseLearned(line),i=r.id-expected-1;if(!used[i])continue;
    const remapped=r.h.map(h=>h<=expected?h:ids[h-expected-1]);
    if(remapped.some(x=>x<=0))throw Error('bad transitive closure');
    ids[i]=expected+1+total;total++;hints+=remapped.length;
    await writeLine(output,render({id:ids[i],c:r.c,h:remapped}));
  }
  output.end();await once(output,'finish');fs.unlinkSync(raw);
  const result={variables:vars,sourceRows:expected,allReplayed:edges.length,retained:total,retainedHints:hints,inputSHA256:await streamFile(cnf),solverProofSHA256:await streamFile(certificate),strictBytes:fs.statSync(name).size,strictSHA256:await streamFile(name)};
  fs.writeFileSync(path.join(directory,'strict-receipt.json'),JSON.stringify(result,null,2)+'\n');console.log(JSON.stringify(result));
}
if(require.main===module)run(...process.argv.slice(2)).catch(e=>{console.error(e);process.exitCode=1});
module.exports={PositiveReplay,parseLearned,run};
