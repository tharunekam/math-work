import {searchStrip,recoverCoordinates,squareWithMaximum,checkBoard} from './optional-strip.mjs';
import fs from 'node:fs';
const data=JSON.parse(fs.readFileSync(new URL('./area-and-coordinate-witnesses.json',import.meta.url),'utf8'));
const positive=data.positive_smallest[0].complete[0];
checkBoard(42,42,positive.tiles,positive.tiles.map(t=>t[0]));
const controls=squareWithMaximum(42,positive.tiles.map(t=>t[0]),searchStrip,recoverCoordinates,{cap:100000,answerCap:8,geometryCap:10000});
if(!controls.solutions.length)throw Error('lost positive 42-square');
for(const board of controls.solutions)checkBoard(42,42,board,board.map(t=>t[0]));
const labels=hex=>Array.from({length:100},(_,i)=>i+1).filter(k=>BigInt('0x'+hex)&1n<<BigInt(k-1));
for(const mask of data.base_anchors.slice(3))for(const side of [16,48,88]){
 const z=searchStrip(side,side,labels(mask),{cap:30000,answerCap:50});
 if(z.limited||z.answers.length)throw Error('small projection changed');
 console.log(mask,side,z.stat.events,z.status);
}
const roots=['391a985033002314062421c60','391b184833002312064421c60','391a984833002342064421c60','391a984833002322064841c60'];
for(const owner of [1,2,3]){
 const omit=BigInt('0x'+roots[owner])|BigInt('0x'+positive.mask);
 const pool=Array.from({length:100},(_,i)=>i+1).filter(k=>!(omit&1n<<BigInt(k-1)));
 const z=searchStrip(96,96,pool,{cap:28000,recover:recoverCoordinates,geometryCap:100,answerCap:6});
 if(z.limited||z.answers.length||z.stat.geometryUnknown)throw Error('96-square exclusion changed');
 console.log(owner,96,z.stat.events,z.status);
}
