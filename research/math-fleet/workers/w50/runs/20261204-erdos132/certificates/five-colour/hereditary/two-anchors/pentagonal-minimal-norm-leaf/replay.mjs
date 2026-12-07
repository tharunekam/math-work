import {table} from './decagon.mjs';
import {generate} from './emit-physical.mjs';
import {readFileSync} from 'node:fs';
const r=table();
if(JSON.stringify(r)!==JSON.stringify(JSON.parse(readFileSync(new URL('./decagon-table.json',import.meta.url),'utf-8'))))throw Error('numeric table differs');
if(generate(r)!==readFileSync(new URL('./PentagonalLeaf.lean',import.meta.url),'utf-8'))throw Error('algebraic replay differs');
console.log(JSON.stringify(r));
