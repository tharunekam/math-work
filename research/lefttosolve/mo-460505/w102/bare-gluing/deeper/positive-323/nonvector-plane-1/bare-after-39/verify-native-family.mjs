import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {verifyPeriodicModel} from './verify-periodic-local-model.mjs';
import {nativeRows} from '../conditional-39/native-host-check/marked-62/census-native-marked-62.mjs';
export function verifyNativeFamily(input) {
  const {A,first,second,signs,absolute,original,banks,selected,verify}=input;
  const table=new Map(signs),pick=new Set(),models=[];
  for(const [support,id] of selected){
    if(pick.has(support))throw Error('duplicated support');
    pick.add(support);
    const r=banks[support].find(row=>row.id===id);if(!r)throw Error('missing native row');
    const H=[0,...r.space,...r.space.map(x=>A.neg[x])].sort((a,b)=>a-b);
    if(H.length!==27||new Set(H).size!==27||H.some(a=>H.some(b=>!H.includes(A.plus(a,b)))))throw Error('not a 27-point subgroup');
    for(const [d,t] of r.cells){
      if(table.has(d)&&table.get(d)!==t)throw Error('inconsistent union of signed tables');table.set(d,t);
    }
    models.push({support,id,H,short:r.short[0]});
  }
  const merged=[...table].sort((a,b)=>a[0]-b[0]),shorts=merged.filter(([,t])=>!t).map(([d])=>d),sc=new Set(shorts);
  if(sc.size>112)throw Error('short capacity');
  for(const a of sc)for(const b of sc)if(a<b&&(sc.has(A.rep[A.plus(a,b)])||sc.has(A.rep[A.minus(a,b)])))throw Error('three collinear shorts');
  const base=verify(first,second,merged,original,A,absolute);
  const checks=models.map(({support,id,H,short})=>{
    const model={period:short,points:H},f=verify(first,model,merged,original,A,absolute),s=verify(second.points,model,merged,original,A,absolute);
    if(f.second_self[27]!==27||s.second_self[27]!==27)throw Error('incorrect native stabilizer');
    return {support,id,with_first:f.cross_intersections,with_second:s.cross_intersections,
      native_self:f.second_self,local:f.local_planes[1]};
  });
  const intersections=[];
  for(let i=1;i<models.length;i++)for(let j=0;j<i;j++){
    const I=models[i].H.filter(x=>models[j].H.includes(x));
    if(I.length!==1&&!(I.length===3&&table.get(A.rep[I.find(x=>x!==0)])===0))throw Error('invalid native plane intersection');
    const intersecting=(27*27)/I.length;
    intersections.push([models[j].support,models[i].support,I.length,intersecting,2187-intersecting]);
  }
  return {sample:323,period:second.period,selected_native_hosts:selected,local_base:base,local_native_checks:checks,
    native_pair_intersections:intersections,assigned_directions:merged.length,assigned_short_directions:sc.size,
    ambient_partial_lines:729*merged.length,distinct_complete_planes:base.distinct_complete_translates+81*models.length,
    complete_macro_table:merged,ambient_solution:false};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [wave,tree,census]=process.argv.slice(2),read=p=>JSON.parse(readFileSync(p));
  if(!census)throw Error('Expected NATIVE_FAMILY_WAVE PERIOD_WAVE PERIOD_CENSUS');
  const r=read(wave),t=read(tree),second=read(census).survivors.find(x=>x.period===r.period),c=prepare();
  if(t.period!==r.period||!second)throw Error('Wrong period');
  const rows=nativeRows(Array.from({length:36},(_,i)=>i)),banks=Array.from({length:36},(_,i)=>rows.get(i));
  const absolute=Buffer.from(c.absolute);for(const d of [148,1266,1297]){const k=d*2187+1834;absolute[k>>3]|=1<<(k&7);}
  const out=verifyNativeFamily({A:c.A,first:c.fragments[0][1],second,signs:t.candidates[r.local_candidate].signs,absolute,original:c.initial,banks,selected:r.best,verify:verifyPeriodicModel});
  console.log(JSON.stringify(out));
}
