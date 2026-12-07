import {createRequire} from 'node:module';
import {readFileSync} from 'node:fs';
import {integralSignedWordCounts as length} from '../../geometry/signed-integral-word-counts.mjs';
const req=createRequire(import.meta.url),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const json=f=>JSON.parse(readFileSync(new URL('./'+f,import.meta.url),'utf8'));
const capDiameter=n=>Math.floor(2*(n-4)/3)+2;
function verify(m,replay=false){
 if(m!==86&&m!==88)throw Error('population');
 const profile=json('signed-split-star-profile.json'),t=profile.complete.profile,rows=profile.levels.find(a=>a.m===m).parts;
 const cert=json('all-protected-left-marks-'+m+'.json'),seen=new Set(),iso=json('isolated-rotations-86-88.json').find(v=>v.K===m/2-1);
 if(!iso||iso.passing||!eq(iso.costs,m===86?{'76':96,'77':48}:{'78':24}))throw Error('fixed isolated rotations');
 if(replay&&!eq(iso,req('./verify-isolated-rotations-86-88.cjs').isolated(iso.K)))throw Error('isolated replay');
 const result={m,fixed:0,isolatedExchanges:0,oneExceptionCapacity:0,capacity:0,charted:0,escapedMarkings:0};
 const census=rows.map(v=>[v.s,v.nParts,v.def,v.lower,v.unpaid.length]);
 if(!eq(census,m===86?[[2,171036,162,137,44],[4,142029,78,54,1]]:[[2,205290,191,159,27],[4,171036,103,79,11]]))throw Error('complete partitions');
 for(const g of rows)for(const r of g.unpaid){const {j,parts,gap}=r,s=g.s;
  if(!j&&!r.allFixed){if(m!==86||s!==2||!(eq(parts,[21,21])&&gap===4||eq(parts,[30,6,6])&&gap===2))throw Error('isolated exchanged components');result.isolatedExchanges++;continue;}
  if(r.allFixed){if(!j){if(!eq(parts,[iso.K])||gap!==8)throw Error('fixed isolated type');}
   else if(gap>2*s+4){if(gap>2*s+8||j<2||parts.some(k=>k>6))throw Error('two additional nearby centers');}
   result.fixed++;continue;}
  const q=parts.find(x=>parts.filter(y=>x===y).length>=2),n=t[q][0]/2,cap=t[j][s/2]+Math.floor((gap-1)/2),R=Math.floor((cap-(s===2?6:4))/3);
  const a=cert.find(v=>eq([v.m,v.s,v.j,v.q,v.n,v.cap,v.parts,v.gap],[m,s,j,q,n,cap,parts,gap]));if(!a||seen.has(a))throw Error('missing or duplicate marking');seen.add(a);
  const rest=parts.slice();rest.splice(rest.indexOf(q),1);rest.splice(rest.indexOf(q),1);
  if(gap===6){const diam=capDiameter(n+1);if(j!==15||!eq(parts,[6,6])||n!==12||j+s/2-1<=n+1||2+diam+4+R+1>=38||4+2*diam+4>=53)throw Error('one exceptional rotation');result.oneExceptionCapacity++;continue;}
  if(gap>4)throw Error('unsupported exchange deficit');
  const diam=Math.min(2*q,capDiameter(n)),fixedDiameter=2*Math.max(0,...rest);
  if(2*R+1>=38||2*R+Math.max(diam,fixedDiameter)>=53){if(rest.length||!a.capacityOnly||diam+3+R>=38||2*diam+2>=53)throw Error('cusp propagation');}
  if(a.capacityOnly){if(j+s/2<=n)throw Error('target can hold sources');result.capacity++;continue;}
  if(a.unpaid.length||!a.records.length)throw Error('unresolved literal markings');
  if(replay&&!eq(a,req('./verify-cusp-translation-rescues.cjs').rescue({m,s,j,q,n,cap,parts,gap},length,m===86)))throw Error('literal transfer replay');
  for(const w of a.records){if(w.cases.length!==w.exposed)throw Error('exposed count');for(const v of w.cases){
    if(v.next<=cap||v.witnesses.reduce((z,x)=>z+x.gain,v.score)!==v.next||v.witnesses.some(x=>x.d+w.diameter>=38||rest.length&&2*x.d+fixedDiameter>=53||x.d+R+1>=53))throw Error('signed translation transport');}
   result.escapedMarkings+=w.exposed;}
  result.charted++;
 }
 if(seen.size!==cert.length)throw Error('unused transfer');return result;
}
const m=Number(process.argv[2]||86);console.log(JSON.stringify(verify(m,process.argv.includes('--replay'))));
