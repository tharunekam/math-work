import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {buildTerminalForest,capacities20} from './forest.mjs';
import {verifyTerminal} from './verify.mjs';
const read = name => readFileSync(new URL(name,import.meta.url),'utf8');
const rows=read('contexts.tsv').trim().split('\n').map(line=>line.split('\t').map(Number));
const bytes=Buffer.from(read('certificate.b64'),'base64'),parts=JSON.parse(read('partitions.json'));
const valid=verifyTerminal(rows,bytes,parts,capacities20());
assert.deepEqual(valid,JSON.parse(read('receipt.json')).independent);
const rebuilt=buildTerminalForest(rows);
const collected=[],indices=new Map(),data=[];
function pack(tree){
  if('parts' in tree){
    const key=tree.parts.join(',');
    if(!indices.has(key)){indices.set(key,collected.length);collected.push(tree.parts);}
    const id=indices.get(key);data.push(128|(id>>>8),id&255);return;
  }
  data.push(tree.split);pack(tree.no);pack(tree.yes);
}
for(const row of rebuilt.roots)pack(row.tree);
assert.deepEqual(collected,parts);assert.deepEqual(Buffer.from(data),bytes);
console.log(JSON.stringify(valid));
