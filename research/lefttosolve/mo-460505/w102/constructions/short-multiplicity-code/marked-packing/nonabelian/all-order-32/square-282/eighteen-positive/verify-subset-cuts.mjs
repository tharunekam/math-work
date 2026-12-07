import fs from 'node:fs';
import {fileURLToPath} from 'node:url';

function fullCut(weights,total) {
 const sorted=weights.slice().sort((a,b)=>a-b);let best=0,witness={r:0,side:'B',weights:[]};
 for(let r=0;r<=sorted.length;r++){
  let B=sorted.length-r,L=sorted.slice(0,r),toL=sorted.slice(r).reduce((s,w)=>s+Math.max(0,r-(total-1-9*w)),0)-3*L.reduce((s,w)=>s+w,0);
  let sc=w=>Math.max(0,B-(total-1-9*w))-3*w;let top=sorted.slice().sort((a,b)=>sc(b)-sc(a)||a-b).slice(0,r);
  let fromL=top.reduce((s,w)=>s+sc(w),0);
  if(toL>best){best=toL;witness={r,side:'B',weights:L};}
  if(fromL>best){best=fromL;witness={r,side:'L',weights:top};}
 }
 return {numerator:best,minimum_internal:Math.ceil(best/2),witness};
}

function sectorTable(){let old=0,bad=[];for(let e=0;e<=1;e++)for(let l=0;l<=13;l++)for(let a=0;a<=5;a++)for(let t=0;t<=21;t++){
 let W=l+4*a+3*t+12*e;if(W%3||W>75)continue;let u=W/3-8;if(u<0)continue;old++;
 let ws=[...Array(l).fill(1),...Array(t).fill(3),...Array(a).fill(4)],c=fullCut(ws,39);if(c.minimum_internal>u)bad.push({pivot_in:e,lights:l,maxima:a,heavies:t,maximum_internal:u,cut:c});
}return {previously_admissible_to_weight_identity_and_75_cap:old,eliminated:bad.length,profiles:bad};}

const r=sectorTable();
const ref=JSON.parse(fs.readFileSync(fileURLToPath(new URL('subset-cut-profiles.json',import.meta.url)),'utf8'));
if(JSON.stringify(r)!==JSON.stringify(ref))throw Error('profile ledger mismatch');
const signed=r.profiles.filter(p=>p.lights===13&&p.maxima===5);
if(r.previously_admissible_to_weight_identity_and_75_cap!==931||r.eliminated!==93||signed.length!==26)throw Error('inconsistent counts');
console.log('PASS 93 exact subset cuts among 931 weighted hyperplane profiles; all 26 full-signed profiles fail');
