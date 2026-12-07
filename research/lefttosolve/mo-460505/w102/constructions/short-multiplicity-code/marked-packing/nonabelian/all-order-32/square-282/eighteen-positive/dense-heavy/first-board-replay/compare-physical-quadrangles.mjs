import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

function compareAll(peerSource, independentSource, board, progress){
 const donor=Function('board',peerSource+`
 const X=[...board.maxima,...board.lights],G=geometry(7),base=validateBoard(board,G);
 return {omissions:allOmissions(X,base,G),pool(o){return fixedStarPool(X,base,o,G);},
   stars(mask,z,D){return starBase(X,base,mask,z,G,D).qs;}};`)(board);
 const mine=Function(independentSource+`
 return {roots:originMasks().map(mask=>assemble(mask)).filter(coherent),
   test(g,z){g.forcedHash=new Set(g.forced.map(([a,b])=>a*2187+b));const v=atPivot(g,z);
   return {pool:v.pool,stars:candidates(g,v).values};}};`)();
 const packed=(q,ord)=>q.slice().sort((a,b)=>a-b).join(',')+'|'+ord.slice().sort((a,b)=>a-b).join(',');
 let cases=0, rows=0;
 for(const [i,g] of mine.roots.entries()){
  const previous=donor.pool(donor.omissions[i]);if(g.mask.join(',')!==donor.omissions[i].join(','))throw Error('omission mismatch');
  if(g.pool.join(',')!==previous.pool.join(',') || g.pivots.join(',')!==previous.by.map(t=>t[0]).join(','))throw Error('initial domain');
  for(const [z,p] of previous.by){
   const B=mine.test(g,z);if(B.pool.join(',')!==p.join(','))throw Error('different eligible physical heavy '+i+' '+z);
   const x=B.stars.map(r=>packed(r.q,r.O)).sort(),y=donor.stars(g.mask,z,p).map(r=>packed(r.q,r.ord)).sort();
   if(x.length!==y.length||x.some((v,k)=>v!==y[k]))throw Error('different physical plane '+i+' '+z);
   cases++;rows+=x.length;
  }
  if(progress)progress(i,cases,rows);
 }
 if(cases!==663||rows!==659217)throw Error('incomplete comparison');
 return {omissions:mine.roots.length,cases,rows,marked_and_ordinary_point_entries:13*rows};
}

const parent=readFileSync(new URL('../../six-full/replay-first-ten-plane-board.mjs',import.meta.url),'utf8');
const ours=readFileSync(new URL('./verify-ten-plane-board.mjs',import.meta.url),'utf8');
const board=JSON.parse(readFileSync(new URL('../../six-full/first-ten-plane-board.json',import.meta.url)));
const i=parent.indexOf('function geometry'), j=parent.indexOf('const dir=');
const a=ours.indexOf('const maximum='), b=ours.indexOf('const select=');
if(i<0||j<=i||a<0||b<=a)throw Error('source entry points changed');
const result=compareAll(parent.slice(i,j),ours.slice(a,b),board);
console.log(JSON.stringify({parent_source_sha256:createHash('sha256').update(parent).digest('hex'),...result}));
