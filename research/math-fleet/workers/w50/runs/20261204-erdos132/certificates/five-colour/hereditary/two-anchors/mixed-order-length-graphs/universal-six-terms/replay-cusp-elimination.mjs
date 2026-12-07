import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {phaseGraph} from '../exact-stars.mjs';
import {classifyShort,exceptionalPins,innerCandidates} from './short-reference-cusps.mjs';
const first=classifyShort(exceptionalPins(),30,[31,61,151],992,4),G=phaseGraph(60);
const secondInputs=[];
for(const row of first.table){
 if(row.passed.some(([j,n])=>60%n!==0))throw Error('first layer escaped the sixtieth roots');
 for(const h of innerCandidates(G,row,2,30,row.passed)){
 const {b,q}=row;
 secondInputs.push({b,q,h,points:[[],[0],[2*b],[0,(2*q+90)%60],[2*b,h]],pin:0,refs:[3,4],dirs:[0,2*b]});
 }}
const second=classifyShort(secondInputs,60,[61,181,241],3904,8);
if(second.table.some(t=>t.passed.length))throw Error('third ray escaped');
const actual=secondInputs.map(r=>({b:r.b,q:r.q,h:r.h,third:innerCandidates(G,r,0,60)}));
if(actual.some(r=>r.third.some(c=>c%2)))throw Error('core outside thirty directions');
const data={first,second,actual};
deepStrictEqual(data,JSON.parse(readFileSync(new URL('cusp-elimination.json',import.meta.url),'utf8')));
console.log(JSON.stringify({firstAngles:first.table.reduce((s,r)=>s+r.tested,0),secondAngles:second.table.reduce((s,r)=>s+r.tested,0),terminalChoices:actual.reduce((s,r)=>s+r.third.length,0)}));
