import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function automorphismOrbits(rows) {
 const n=rows.length,V=rows.map((_,i)=>i),bit=(r,i)=>r>>i&1,degree=rows.map(r=>V.filter(j=>bit(r,j)).length);
 const perm=Array(n).fill(-1),autos=[];function extend(used,assigned) {
  if(assigned.length===n){autos.push([...perm]);return}
  let best=null,choices=[];
  for(const i of V)if(perm[i]===-1){
   const c=V.filter(v=>!bit(used,v)&&degree[i]===degree[v]&&assigned.every(k=>bit(rows[i],k)===bit(rows[v],perm[k])));
   if(best===null||c.length<choices.length){best=i;choices=c;if(!c.length)break}
  }
  for(const v of choices){perm[best]=v;extend(used|(1<<v),assigned.concat(best));perm[best]=-1}
 }
 extend(0,[]);const out=[],touched=new Set();for(const i of V)if(!touched.has(i)){const o=[...new Set(autos.map(p=>p[i]))].sort((a,b)=>a-b);o.forEach(v=>touched.add(v));out.push(o)}
 if(JSON.stringify(out)!==JSON.stringify([[0,3,11,12],[1,2,7,10],[4],[5,6,8,9]])||autos.length!==8)throw Error('Original automorphism orbits');
 return autos;
}

function checkSymmetryThreshold(rows,A) {
 const V=rows.map((_,i)=>i),n=A.length,ids=A.map((_,i)=>i),index=new Map(A.map((p,i)=>[p.join(','),i]));
 const mul=A.map(p=>A.map(q=>index.get(q.map(j=>p[j]).join(','))));
 const id=A.findIndex(p=>V.every(i=>p[i]===i)),bit=(m,i)=>m>>i&1;
 const compose=(p,m)=>V.reduce((a,i)=>bit(m,i)?a|(1<<p[i]):a,0);
 const orders=ids.map(i=>{let k=id,n=0;do{k=mul[k][i];n++}while(k!==id);return n});
 const rotation=A.findIndex(p=>p[0]===12&&p[12]===3&&p[1]===7&&p[5]===8);
 if(orders[rotation]!==4||n!==8)throw Error('rotation');
 const targets=[{support:31,classes:[[0],[1],[2],[3],[4]]},{support:1270,classes:[[1,10],[2,7],[4],[5],[6]]}];
 for(const {support,classes} of targets){
  const a=classes.flat(),reps=classes.map(c=>c[0]);
  if(new Set(a).size!==a.length||a.reduce((s,i)=>s|(1<<i),0)!==support)throw Error('class partition');
  for(const cl of classes)if(cl.some(i=>(rows[i]&support)!==(rows[cl[0]]&support)))throw Error('not twins');
  for(const i of reps)if(reps.filter(j=>bit(rows[i],j)).length!==2)throw Error('not pentagon');
 }
 const blows=[];for(let m=0;m<8192;m++){
  const by=new Map();for(const i of V)if(bit(m,i))by.set(rows[i]&m,i);
  const reps=[...by.values()];if(reps.length===5&&reps.every(i=>reps.filter(j=>bit(rows[i],j)).length===2))blows.push(m);
 }
 const subgroups=[];for(let m=1;m<1<<n;m++){
  const S=ids.filter(i=>bit(m,i));if(!bit(m,id)||!S.every(i=>S.every(j=>bit(m,mul[i][j]))))continue;
  const active=blows.filter(mask=>S.every(g=>compose(A[g],mask)===mask));
  const hasRotation=S.some(i=>orders[i]===4);
  const orbits=[],seen=new Set;for(const i of V)if(!seen.has(i)){const o=[...new Set(S.map(g=>A[g][i]))].sort((u,v)=>u-v);o.forEach(j=>seen.add(j));orbits.push(o)}
  const prescribed=targets.filter(t=>S.every(g=>compose(A[g],t.support)===t.support)).map(t=>t.support);
  if(hasRotation){if(JSON.stringify(orbits)!==JSON.stringify([[0,3,11,12],[1,2,7,10],[4],[5,6,8,9]])||active.length)throw Error('different fixed simplex')}
  else if(!prescribed.length)throw Error('no invariant sharp witness');
  subgroups.push({members:S,containsOrderFour:hasRotation,fixedCompletePentagonSupports:active.length,explicitWitnesses:prescribed});
 }
 if(blows.length!==324||subgroups.length!==10||subgroups.filter(s=>s.containsOrderFour).length!==2)throw Error('subgroup census');
 return {eightOriginalAutomorphisms:A,orders,rotation:A[rotation],subgroups,balancedSupports:blows.length};
}

const guard=readFileSync(new URL('../../c00-sharpness/C00PrimitiveGuard.lean', import.meta.url),'utf8');
if(createHash('sha256').update(guard).digest('hex')!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('original guard');
const table=guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
const rows=[...table.matchAll(/\| \d+ => (\d+)/g)].map(m=>Number(m[1]));
console.log(JSON.stringify(checkSymmetryThreshold(rows,automorphismOrbits(rows)),null,2));
