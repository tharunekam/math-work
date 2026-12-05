import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

const directory = new URL('../receipts/thirteen-word-orbits/',import.meta.url);
function table(name) {
  return readFileSync(new URL(name,directory),'utf8').trimEnd().split(/\r?\n/).slice(1).map(row=>row.split('\t'));
}
const profiles=table('projective-squared-spectra.tsv');
const reps=table('representatives.tsv');
function norm(u,v) { return u*u+u*v+v*v; }
function dist(a,b) { return norm(a[0]-b[0],a[1]-b[1]); }
const origin=[0,0];
const grid=[];
for(let u=-8;u<=8;u++) for(let v=-8;v<=8;v++) grid.push([u,v]);
function matrix(word,values) {
  const A=Array.from({length:13},()=>Array(13).fill(-1));
  let w=BigInt(word);
  for(let i=0;i<13;i++) for(let j=i+1;j<13;j++){
    const c=Number(w&7n);w>>=3n;
    A[i][j]=A[j][i]=values?values[c]:c;
  }
  assert.equal(w,0n);
  for(let i=0;i<13;i++) A[i][i]=values?0:-1;
  return A;
}
function fingerprint(A) {
  const classes=new Map();
  for(let i=0;i<13;i++) for(let j=i+1;j<13;j++) {
    const d=A[i][j];
    if(!classes.has(d)) classes.set(d,Array(13).fill(0));
    classes.get(d)[i]++;classes.get(d)[j]++;
  }
  return [...classes.values()].map(ds=>ds.sort((a,b)=>a-b).join(',')).sort().join(';');
}
function canonical(points) {
  let best;
  for(let flip=0;flip<2;flip++) {
    let a=points.map(([u,v])=>flip?[u+v,-v]:[u,v]);
    for(let rot=0;rot<6;rot++){
      const lo=Math.min(...a.map(p=>p[0])),lv=Math.min(...a.map(p=>p[1]));
      const key=a.map(([u,v])=>(u-lo)+','+(v-lv)).sort().join(';');
      if(best===undefined||key<best)best=key;
      a=a.map(([u,v])=>[-v,u+v]);
    }
  }
  return best;
}
const repByProfile=new Map(reps.map(r=>[fingerprint(matrix(r[4])),+r[0]]));
assert.equal(repByProfile.size,325);
const embeddings=[],byShape=new Map(),diameters={};
for(const f of profiles) {
  if(+f[4]!==1)continue;
  const id=+f[0],lengths=f[5].split(',').map(Number);
  const A=matrix(reps[id][4],lengths);
  let anchor;
  for(let i=0;i<13&&!anchor;i++)for(let j=i+1;j<13&&!anchor;j++)if(A[i][j]===1)anchor=[i,j];
  assert(anchor);
  const [u,v]=anchor;
  const options=A.map((row,i)=>grid.filter(p=>dist(p,origin)===A[i][u]&&dist(p,[1,0])===A[i][v]));
  const third=options.findIndex(o=>o.some(q=>q[1]>0));
  assert(third>=0);
  const thirdPoint=options[third].find(q=>q[1]>0);
  const points=options.map((o,i)=>{
    const q=o.filter(p=>dist(p,thirdPoint)===A[i][third]);
    assert.equal(q.length,1);
    return q[0];
  });
  for(let i=0;i<13;i++)for(let j=i+1;j<13;j++) assert.equal(A[i][j],dist(points[i],points[j]));
  const key=canonical(points);assert(!byShape.has(key));byShape.set(key,id);
  const diameter=Math.max(...lengths);
  diameters[diameter]=(diameters[diameter]??0)+1;
  embeddings.push([id,+f[2],u,v,third,points.map(p=>p.join(',')).join(';')].join('\t'));
}
function lensEnumeration(maxDiameter) {
  const seen=new Map(),anchored={},lenses={};
  for(let D=1;D<=maxDiameter;D++) {
    const ends=grid.filter(p=>dist(origin,p)===D);
    const orbits=new Map();
    for(const e of ends)orbits.set(canonical([origin,e]),e);
    for(const a of orbits.values()){
      const B=grid.filter(p=>dist(p,origin)>0&&dist(p,a)>0&&dist(p,origin)<=D&&dist(p,a)<=D);
      lenses[D]=(lenses[D]??[]).concat(B.length+2);
      const chosen=[origin,a];
      function extend(start){
        if(chosen.length===13) {
          anchored[D]=(anchored[D]??0)+1;
          const key=canonical(chosen);
          if(seen.has(key))return;
          const A=chosen.map((p,i)=>chosen.map((q,j)=>i===j?0:dist(p,q)));
          const freq=new Map();
          for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)freq.set(A[i][j],(freq.get(A[i][j])??0)+1);
          const rare=[...freq.values()].filter(c=>c<=13).length;
          seen.set(key,{D,rare,q:freq.size,rep:repByProfile.get(fingerprint(A))??null,fixed:byShape.get(key)??null});
          return;
        }
        for(let i=start;i<=B.length-(13-chosen.length);i++){
          if(chosen.every(p=>dist(p,B[i])<=D)){
            chosen.push(B[i]);extend(i+1);chosen.pop();
          }
        }
      }
      extend(0);
    }
  }
  return {seen,anchored,lenses};
}
const {seen,anchored,lenses}=lensEnumeration(16);
const tally={},unfixed=[],extremal_ids=[],diam16three=[];
for(const[k,z]of seen){
  const t=z.D+'|'+z.q+'|'+z.rare;tally[t]=(tally[t]??0)+1;
  if(z.D<=13 && z.fixed===null)unfixed.push({shape:k,...z});
  if(z.D<=13&&z.rare===3)extremal_ids.push(z.fixed);
  if(z.D===16&&z.rare<=3)diam16three.push({shape:k,...z});
}
extremal_ids.sort((a,b)=>a-b);
assert.deepEqual(extremal_ids,profiles.filter(x=>+x[2]===3).map(x=>+x[0]));
assert.equal(embeddings.length,321);
const coordinates='orbit\trare\tunit_from\tunit_to\tthird_anchor\taxis_coordinates_in_original_site_order\n'+embeddings.join('\n')+'\n';
const summary={rigid_orbits:embeddings.length,edge_lengths_verified:embeddings.length*78,diameters,
  lattice_basis:'(1,0), (1/2,sqrt(3)/2)',max_squared_diameter:16,diameter_lenses:lenses,
  diameter_anchored:anchored,congruence_classes:seen.size,histogram_by_diameter_palette_rare:tally,
  extremal_ids_at_diameter_at_most_13:extremal_ids,unfixed_at_diameter_at_most_13:unfixed,
  at_most_three_rare_with_diameter_16:diam16three};
if(process.argv.includes('--coordinates')) process.stdout.write(coordinates);
else console.log(JSON.stringify(summary,null,2));
