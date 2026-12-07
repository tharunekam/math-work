'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs'),{mixedParts}=require('./verify-mixed-terminal-68.cjs');
const {transfer}=require('./terminal-transfers-80.cjs'),{verify:near}=require('./near-left-translations-at-80.cjs');
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){
 const z=require('./mixed-80-signed-profile-and-partitions.json'),table=require('./terminal-transfers-80.json');
 if(replay){const profile=fixedProfile(3,40,2),t=profile.profile,f=Object.fromEntries(t.map((r,q)=>[q,q%2?2*Math.ceil(r[0]/4):r[0]/2]));
  if(!eq(z,{profile,parts:mixedParts(80,t,f)}))throw Error('signed height recurrence');}
 if(!eq(z.parts.map(r=>[r.s,r.nParts,r.def,r.lower,r.unpaid.length]),[[2,97446,185,134,20],[4,80524,190,127,26]]))throw Error('partitions');
 const seen=new Set(),stats={fixedPositive:0,emptyFixed:0,isolatedRepeated:0,smallRadius:0,propagated:0},positive=[];
 const t=z.profile.profile;
 for(const g of z.parts)for(const r of g.unpaid){const s=g.s,j=r.j,parts=r.parts,gap=r.gap;
  if(!j){
   if(s!==4)throw Error('unlisted isolated case');
   if(r.allFixed){if(!eq(parts,[38])||gap!==10)throw Error('fixed isolated');stats.emptyFixed++;}
   else{if(gap>4)throw Error('split rotation deficit');stats.isolatedRepeated++;}continue;
  }
  if(r.allFixed){if(gap>2*s+4)throw Error('one paired neighbor per cusp');stats.fixedPositive++;continue;}
  const cnt=new Map();for(const k of parts)cnt.set(k,1+(cnt.get(k)||0));const q=[...cnt].find(x=>x[1]>=2)[0],cap=t[j][s/2]+Math.floor((gap-1)/2),n=t[q][0]/2;
  const row=table.find(v=>v.s===s&&v.j===j&&v.q===q&&v.n===n&&v.cap===cap);if(!row)throw Error('unlisted pure target');seen.add(row);
  const R=Math.floor((cap-(s===2?5:2))/3);
  if(2*R+1<34&&2*R+2*Math.max(...parts)<53){stats.smallRadius++;}
  else{
   if(s!==4||!eq(parts,[q,q]))throw Error('propagation geometry');
   const holes=gap===8?1:0,smallDiameter=q===6&&holes?5:2*q;
   if(smallDiameter+2*(holes+1)+1+R>=34||2*smallDiameter+2*(holes+1)>=53||n+holes>=j+2)throw Error('propagation margins');
   if(gap===8&&(q!==6||n!==12||j!==13||2*q+2+1+R>=34||n+1>=j+2))throw Error('enlarged hexagon');
   stats.propagated++;
  }
  if(replay&&!eq(row,transfer({s,j,q,n,cap})))throw Error('transfer replay');
  if(row.capacityOnly){if(j+s/2<=n)throw Error('capacity');continue;}
  const alive=row.records.reduce((sum,a)=>sum+a.exposed,0);if(alive){if(s!==4||q!==13||j!==6||cap!==29||alive!==20)throw Error('other exposed markings');positive.push(alive);}
  if(gap>4&&!(s===4&&j===13&&q===6&&gap===8))throw Error('paired growth');
 }
 if(seen.size!==table.length||!eq(positive,[20]))throw Error('transfer coverage');
 const fixed=require('./fixed-even-38-through-69.json');if(fixed.K!==38||Object.values(fixed.rows).some(v=>v[1]))throw Error('38-site exposure');
 const w=require('./near-left-translations-at-80.json');
 if(replay&&!eq(w,near())||w.records.length!==20||w.diameters.some(x=>x!==11)||w.records.some(r=>r.score!==29||r.witness.distance>6))throw Error('twenty actual left translations');
 return {size:80,splitCases:z.parts.map(r=>[r.s,r.nParts,r.unpaid.length]),stats,transferTypes:table.length,remainingMarkings:w.records.length};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={verify};
