import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {decodeFootprint} from '../footprint20/codec.mjs';
import {compileExact,exactMember} from './compile.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const {yes}=decodeFootprint(Buffer.from(read('../footprint20/decision.b64'),'base64'));
const table=compileExact(yes),truth=new Uint8Array(1<<22);
for(const [mask] of yes)truth[mask]=1;
const lean=read('Positive22.lean');
const rows=lean.split('private def rows : Array Nat := #[')[1].split(']')[0].split(',').map(Number);
assert.deepEqual(rows,table.encoded);
let accepted=0;
for(let p=0;p<truth.length;p++){const bit=exactMember(table,p);assert.equal(bit,Boolean(truth[p]));accepted+=Number(bit);}
assert.equal(accepted,41942);assert.equal(table.root,17692);
assert.equal(exactMember(table,1<<22),false);
console.log(JSON.stringify({checked:truth.length,accepted,nonterminals:rows.length,root:table.root}));
