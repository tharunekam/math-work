import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {modelState,nativeRows} from './census-native-marked-62.mjs';
import {nativeSupportScreen} from './native-support-screen.mjs';

export const supports=[6,4,20,13,24,10,3,19,29,21,27,7,5,0,33,30,16,18,8,31,23,35,9,32,25,15,28,34,17,11,26,22,2,14,12];
export const residualSums=[502,980,1098,1572,1977,1978];

export function prepare(id) {
  const {E,allowed}=modelState(id),banks=nativeRows(supports);
  for(const s of supports){
    const rows=banks.get(s),root=E.check(null,allowed,[],[],nativeSupportScreen([rows],{withIds:true}));
    if(root.terminal || !root.native)throw Error('Initial required support failed: '+s);
    const ids=new Set(root.native.survivorIds[0]);
    banks.set(s,rows.filter(r=>ids.has(r.id)));
  }
  const native=nativeSupportScreen(supports.map(s=>banks.get(s)),{withIds:true,propagateSigned:true});
  return {E,allowed,banks,native};
}

export function classifyNative(id) {
  const {E,allowed,banks,native}=prepare(id),roots=[];
  for(const t of residualSums){
    const v=E.check(null,allowed,[],[[108,t]],native);
    const rec={t,terminal:v.terminal,pts:v.points.length,best:v.best,
      counts:v.native?.counts,ids:v.native?.survivorIds?.[0],passes:v.passes};
    if(!v.terminal){
      rec.rows=[];
      for(const mid of rec.ids){
        const model=banks.get(6).find(m=>m.id===mid);
        const q=E.check(null,allowed,[],[[108,t],...model.cells],native);
        rec.rows.push({native6:mid,terminal:q.terminal,pts:q.points.length,best:q.best,
          counts:q.native?.counts,passes:q.passes});
      }
    }
    roots.push(rec);
  }
  return {id,supports,roots};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [mode,id,out]=process.argv.slice(2);
  if(mode!=='classify'||![1379,1380,2748].includes(Number(id))||!out)throw Error('Expected classify NATIVE_ID OUTPUT.json');
  writeFileSync(out,JSON.stringify(classifyNative(Number(id)))+'\n');
}
