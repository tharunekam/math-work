'use strict';
const H=require('./high-real-sections.js'),L=require('./high-line-rectangles.js'),{chartSupports}=require('./high-step-supports.js');
const Z=require('./high-symbolic.js'),{partial}=require('../four-short-ruler/partial-hosts.js'),{S}=require('../six-higher-model-nine-real-census.js');
function complete(stepRows,pointRows,lineRows){
 const terms=[],fixed=[],positiveLines=[];let points=0,rich=0,physical=0,steps=0,lines=0,exceptional=0;
 const full=new Set(),degrees={};const expected=[1,3,4,7,9,12,13,16],pins=[-2,-1,1,2];
 if(stepRows.length!==11||pointRows.length!==11||lineRows.length!==11)throw Error('eleven source charts required');
 for(let i=0;i<11;i++){const z=stepRows[i],v=pointRows[i],l=lineRows[i];if(i!==z.i||i!==v.i||i!==l.i||v.lo!==0||v.hi!==z.roots.length)throw Error('incomplete chart');
  const map=new Map(l.rows.map(a=>[[a.j,a.k].join(),a]));if(map.size!==l.rows.length)throw Error('repeated line');
  for(const r of z.roots)full.add(r.I.join());steps+=z.roots.length;points+=v.stats.points;rich+=v.stats.rich;physical+=v.stats.physical;
  for(const s of v.hits){const r=z.roots[s.j];if(r.I.join()!==[S/2n,S/2n].join())throw Error('unexpected real step');
   const A=s.L.map(I=>{const [lo,hi]=I.map(BigInt);if(lo!==hi||4n*lo%S)throw Error('nonintegral scaled label');return Number(4n*lo/S);}).sort((a,b)=>a-b);
   if(A.join()!==expected.join())throw Error('unresolved palette');fixed.push([i,s.j,A]);}
  for(const r of v.lines)for(const [k,g]of r.lines.entries()){lines++;const id=[r.j,k].join(),row=map.get(id);if(!row)throw Error('missing line grade');map.delete(id);
   for(const part of row.pieces)for(const o of part.out){exceptional++;
    // The unique surviving coordinate is the unspecified eighth distance divided by the unit of squared length.
    const cutoff=Z.charts()[i].K.at(-1);if(o.wild||o.polys.some(p=>JSON.stringify(p)!=='[[],["1"]]')||row.pivot!==1||Z.key(cutoff)!=='||1')throw Error('unresolved positive-dimensional palette');
    positiveLines.push([i,r.j,k,o.pair]);}}
  if(map.size)throw Error('foreign line grade');terms.push([i,z.roots.length,v.stats.points,v.stats.rich,v.hits.length,l.rows.length]);
 }
 const terminal=partial(expected,false,{pins});if(terminal.fail||terminal.low2>9||terminal.orders[17]!==16||terminal.orders[18]!==1||terminal.big!==17)throw Error('terminal spectrum');
 return {terms,steps,distinctSteps:full.size,positivePaletteSections:points,threeOrbitSections:rich,threeRealOrbitSections:physical,strongLines:lines,residualPairsAtZeroLabel:positiveLines,survivingFixedSections:fixed,terminal};
}
function replay(recompute=false){const steps=[],points=[],lines=[];for(let i=0;i<11;i++){const n=String(i).padStart(2,'0'),z=recompute?chartSupports(i):require('./high-steps-'+n+'.json'),v=recompute?H.batch(i,z.roots,0,z.roots.length):require('./high-physical-'+n+'.json');steps.push(z);points.push(v);}
 const l=recompute?steps.map((s,i)=>L.chart(i,s,points[i])):require('./high-line-fields.json');return complete(steps,points,l);}
if(require.main===module)console.log(JSON.stringify(replay(process.argv.includes('--recompute')),null,2));module.exports={complete,replay};