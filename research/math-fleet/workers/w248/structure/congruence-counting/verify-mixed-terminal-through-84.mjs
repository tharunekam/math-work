import {createRequire} from 'node:module';
import {readFileSync} from 'node:fs';
import {integralSignedWordCounts as length} from '../../geometry/signed-integral-word-counts.mjs';
const req=createRequire(import.meta.url),json=n=>JSON.parse(readFileSync(new URL('./'+n,import.meta.url),'utf8'));
const {singleTransfer}=req('./physical-single-cusp-transfer.cjs'),{adjacentTransfer}=req('./physical-adjacent-cusp-transfer.cjs'),{enumerateCandidates}=req('./verify-terminal-through-32.cjs'),{rescue}=req('./verify-cusp-translation-rescues.cjs');
const {reflected,evenReflected}=req('./reflected-odd-terminal.cjs');
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(replay=false){
 const profile=json('signed-split-star-profile.json'),proof=json('mixed-terminal-through-84-placements.json'),t=profile.complete.profile;
 const syst=json('all-signed-principal-systoles-through-58.json').classes;
 if(syst.filter(r=>r.length===50).length!==43||syst.some(r=>r.n%2===1&&r.length<52))throw Error('odd levels');
 let chainMin=Infinity;
 for(let L=53;L<=100;L++){
  const h=Math.max(0,Math.floor((65-L)/4)+1),bound=4+2*Math.ceil(3*L/2)+4*h;
  chainMin=Math.min(chainMin,bound);
 }if(chainMin!==178)throw Error('opposite-chain count');
 const fixed=proof.fixed;if(!eq(fixed.map(z=>[z.K,z.cap,z.rows]),[[40,73,{'72':[1592,8,0,4,0],'73':[624,0,0,0,0]}],[41,75,{'74':[528,0,0,0,0]}]]))throw Error('isolated pure charts');
 if(!eq(proof.fortyDiameters,[[72,17],[72,17],[72,25],[72,25],[72,17],[72,17],[72,25],[72,25]]))throw Error('fixed supports');
 if(replay){
  req('./verify-signed-split-star-profile.cjs').verify();
  if(!eq(fixed,[evenReflected(40,73),reflected(41,75)]))throw Error('fixed-center replay');
  const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],inv=([a,b,c,d])=>[d,-b,-c,a];
  const di=evenReflected(40,73,{shapes:true}).shapes.map(r=>[r.size,Math.max(...r.A.flatMap(a=>r.A.map(b=>length(mul(inv(a),b)).projectiveHeight)))]);
  if(!eq(di,proof.fortyDiameters))throw Error('center diameters');
 }
 const seen=new Set(),used=new Set(),summaries=[];
 for(const m of [82,84]){const cert=profile.levels.find(v=>v.m===m),stat={fixedIsolated:0,fixedPositive:0,capacity:0,transfers:0,escapes:0};
  const expected=m===82?[[2,117862,101,82,28],[4,97446,46,31,0]]:[[2,142029,118,95,15],[4,117862,62,49,6]];
  if(!eq(cert.parts.map(g=>[g.s,g.nParts,g.def,g.lower,g.unpaid.length]),expected))throw Error('partition ledger');
  for(const g of cert.parts)for(const r of g.unpaid){const {j,parts,gap}=r,s=g.s;
   if(!j){if(!r.allFixed||s!==2||!eq(parts,[m/2-1])||gap!==8)throw Error('isolated');stat.fixedIsolated++;continue;}
   if(r.allFixed){if(gap>(parts.length?2*s+4:2*s+8)||!parts.length&&j<2)throw Error('fixed nearby sources');stat.fixedPositive++;continue;}
   const q=parts.find(k=>parts.filter(x=>x===k).length>=2),cap=t[j][s/2]+Math.floor((gap-1)/2),n=t[q][0]/2;
   const opts={s,j,q,n,cap},z=proof.transfers.find(v=>Object.entries(opts).every(([k,x])=>v[k]===x));if(!z||gap>4)throw Error('missing extremal transfer');seen.add(z);
   const R=Math.floor((cap-(s===2?6:4))/3);
   if(2*R+1>=34||2*R+2*Math.max(...parts)>=53){
    if(!eq(parts,[q,q])||!z.capacityOnly||2*q+3+R>=34||4*q+2>=53)throw Error('cusp propagation');
   }
   if(z.capacityOnly){if(j+s/2<=n)throw Error('capacity');stat.capacity++;continue;}
   if(replay){const shapes=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
    if(!eq(shapes.map(a=>(s===2?singleTransfer:adjacentTransfer)(a,j,cap)),z.records))throw Error('residue-independent transfer');}
   const alive=z.records.reduce((v,a)=>v+a.exposed,0);stat.transfers++;
   if(!alive)continue;
   const a=proof.rescues.find(b=>Object.entries(opts).every(([k,x])=>b[k]===x));
   if(!a||a.unpaid.length||!eq(a.records.map(w=>w.exposed),z.records.map(w=>w.exposed)))throw Error('marked translations');
   if(replay&&!used.has(a)&&!eq(a,rescue({m:a.m,...opts,parts:a.parts},length)))throw Error('literal translation replay');used.add(a);
   const rest=parts.slice();rest.splice(rest.indexOf(q),1);rest.splice(rest.indexOf(q),1);
   for(const rec of a.records)for(const b of rec.cases){
    if(b.next<=cap||b.witnesses.reduce((v,w)=>v+w.gain,b.score)!==b.next||b.witnesses.some(w=>w.d+rec.diameter>=34||rest.length&&2*w.d+2*Math.max(...rest)>=53||w.d+R+1>=50))throw Error('transport margin');
   }stat.escapes+=alive;
  }summaries.push({m,...stat});
 }
 if(seen.size!==proof.transfers.length||used.size!==proof.rescues.length)throw Error('unused certificate');
 return {chainMin,summaries};
}
console.log(JSON.stringify(check(process.argv.includes('--replay'))));
