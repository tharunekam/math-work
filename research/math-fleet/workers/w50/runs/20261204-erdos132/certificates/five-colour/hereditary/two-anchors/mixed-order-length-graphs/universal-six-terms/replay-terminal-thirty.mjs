import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {escape} from './terminal-off-grid.mjs';
import {terminalInside} from './terminal-in-grid.mjs';
const data={outer:escape(),inner:terminalInside()};
deepStrictEqual(data,JSON.parse(readFileSync(new URL('terminal-thirty-receipt.json',import.meta.url),'utf8')));
if(data.outer.cases.some(c=>c.pins.some(p=>p.passes.length))||data.inner.some(c=>c.next.some(x=>x.length)))throw Error('unresolved neighbor');
console.log(JSON.stringify({verifiedOffGrid:data.outer.tested,orders:data.outer.Nlist.length,verticesPerTree:7,edgesPerTree:6}));
