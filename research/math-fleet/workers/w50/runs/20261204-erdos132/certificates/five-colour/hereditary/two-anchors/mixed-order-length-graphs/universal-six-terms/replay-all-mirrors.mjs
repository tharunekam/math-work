import {scanMirrors,detMirror} from './orbit-sieve.mjs';
import {deepStrictEqual} from 'node:assert';
import {readFileSync} from 'node:fs';
const all=[[1,0],[1,2],[2,0],[2,2]].map(([i,j])=>scanMirrors(detMirror,0,1000,i,j));
deepStrictEqual(all,JSON.parse(readFileSync(new URL('mirror-orbit-verdict.json',import.meta.url),'utf8')));
if(all.some(s=>s.survivors.length))throw Error('ordered nonpure mirror comparison survived');
console.log(JSON.stringify(all.map(s=>({targets:[s.ii,s.jj],orbits:s.results.reduce((n,r)=>n+r.visited,0),proper:s.results.reduce((n,r)=>n+r.tested,0),survivors:s.survivors.length}))));
