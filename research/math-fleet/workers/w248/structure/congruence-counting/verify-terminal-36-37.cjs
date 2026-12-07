'use strict';
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(K,replay=false){
 if(K!==36&&K!==37)throw Error('invalid population');
 const input=require(K===36?'./reflected-disconnected-inventory-36.json':'./reflected-inventory-37.json'),{raw,spec}=input;
 const conn=require('./verify-connected-36-37.cjs').verify(replay);
 if(!equal(conn,require('./connected-terminal-36-37.json')))throw Error('connected archive');
 if(replay){
  const profile=require('./compact-terminal-profile.cjs').fixedProfile(3,K,0).profile.map(x=>x[0]/2);
  const p=require('./verify-reflected-terminal-through-55.cjs'),m=require('./reflected-odd-terminal.cjs'),rr=p.partitions(K,profile);
  if(!equal(raw,rr)||!equal(spec,p.spectrum(rr,profile,K,m.reflected,m.evenReflected)))throw Error('component profile');
 }
 const counts=[0,0,0,0,0];for(const z of spec.combos){const n=z.parts.length;if(n<2||n>4||z.parts.reduce((a,b)=>a+b,0)!==K||z.budget<0||z.sizes.reduce((a,b)=>a+b,0)+z.budget!==2*K-1)throw Error('spectrum budget');counts[n]++;}
 const pairs=spec.combos.filter(x=>x.parts.length===2);
 let orientations=0,disjoint=0,remote=0,rotations=0,exchanged=0;
 for(let start=0;start<pairs.length;start+=9){
  const end=Math.min(start+9,pairs.length);
  const z=require(K===36&&start===0?'./certified-terminal-pairs-36-0-9.json':'./checked-terminal-pairs-'+K+'-'+start+'-'+end+'.json');
  if(z.K!==K||z.start!==start||z.end!==end)throw Error('pair interval');
  const expected=[];for(let i=start;i<end;i++){const v=pairs[i];expected.push([i,false]);if(v.parts[0]===v.parts[1]&&v.sizes[0]===v.sizes[1])expected.push([i,true]);}
  if(!equal(z.rows.map(r=>[r.index,r.exchange]),expected))throw Error('pair orientations');
  if(replay){const run=require('./verify-reflected-pair-shard.cjs').pairShard;
   const rr=[];for(let i=start;i<end;i++)rr.push(...run(input,i,i+1,true,K===36&&i===2).rows);
   if(!equal(z.rows,rr))throw Error('pair replay '+start);
  }
  for(const r of z.rows){const v=pairs[r.index],f=r.far;
   if(!equal([r.q,r.h],v.parts)||!equal([r.n,r.m],v.sizes)||r.b!==v.budget||r.near.withBoth!==0||f.unresolved!==0||r.holes.length)throw Error('marked pair');
   if(f.largeLocalCannot+f.translationCannot+f.smLocalCannot+f.bothCrossCannot!==f.shapePairs)throw Error('remote cases');
   if(K===36&&r.index===2&&r.exchange&&r.near.exchangeEligible!==398388)throw Error('coherent exchanges');
   orientations++;disjoint+=r.near.disjoint;remote+=f.shapePairs;rotations+=r.near.withRot;if(r.exchange)exchanged++;
  }
 }
 const triple=require('./check-three-component-deletions-36-37.cjs').verify(K,replay);
 if(triple.rows!==counts[3]||triple.smallerPairs.some(x=>x>=K))throw Error('nondecreasing dependency');
 const quad=require('./four-components-36-37.json');
 if(replay&&!equal(quad,require('./verify-four-components-36-37.cjs').verify()))throw Error('four-component replay');
 for(const z of spec.combos.filter(x=>x.parts.length===4)){
  const tags=z.parts.map((q,i)=>[q,z.sizes[i]]),others=tags.filter(v=>!equal(v,[6,12]));
  if(others.length===1){const [q,n]=others[0],t=quad.threeHexagons.find(r=>r.q===q&&r.n===n&&r.b===z.budget);
   if(!t||t.fixedPair||t.embedsPair||t.nearFixed||t.largeBoth||t.fourBoth||t.embedsTriple&&t.remote?.possible!==0)throw Error('three six-cycles');
  }else if(others.length===2){const [[q,n],[h,m]]=others,t=quad.twoAndTwo.find(r=>r.q===q&&r.n===n&&r.j===h&&r.m===m&&r.b===z.budget);
   if(!t||t.abFixed||t.ahFixed||t.bhFixed||t.hhFixed||t.absorbB||t.absorbHH||t.farPossible||t.largeBoth||t.allBoth)throw Error('two six-cycles');
  }else throw Error('unexpected four-component type');
 }
 return {K,raw:raw.length,spectra:spec.combos.length,components:counts.slice(2),orientations,exchanged,disjoint,remoteShapePairs:remote,nearRotation:rotations,smallerPairs:triple.smallerPairs,connected:(K===36?conn.even:conn.odd).rows};
}
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),process.argv.includes('--replay'))));module.exports={verify};
