import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {engine,loadCaseInputs} from './partner-domains.mjs';
import {nativeSupportScreen} from './native-support-screen.mjs';
import {rebuildNativeRows} from '../../../../template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const dig=x=>createHash('sha256').update(JSON.stringify(x)).digest('hex');
const pointHashes={1379:'4387ba9ca97ee5f4b0fb94ff6a39a46ddc13780b6ae5127d9ca8d93a9985bed5',1380:'4387ba9ca97ee5f4b0fb94ff6a39a46ddc13780b6ae5127d9ca8d93a9985bed5',2748:'850e87f1c36d70d22d14adfdd5b825e1f54a8df1e4179cb49d1a4b4edc41c72f'};
export function modelState(id) {
  const {root,physical,arrows,model,mask}=loadCaseInputs(id),domain=read('point-domain-'+id+'.json').rounds.at(-1).remaining;
  if(dig(domain)!==pointHashes[id])throw Error('Point domain integrity failure.');
  const allowed=new Uint8Array(2187);for(const x of domain)allowed[x]=1;
  return {E:engine(root,physical,arrows,model,mask,{periods:true,partition:true,exactTail:true,exterior:true,packing:true}),allowed};
}
export function nativeRows(selected) {
  const spec=read('../../../../template-bank/joint-independent/global-cap/native-short-equivalences-and-1996.json');
  const receipt=read('../../../../template-bank/joint-independent/global-cap/native-36-original-survivor-bitmaps.json');
  const banks=new Map(selected.map(i=>[i,[]]));
  const summary=rebuildNativeRows(spec.coordinate_catalogue,receipt.supports,Array.from({length:36},()=>new Set()),row=>{
    if(banks.has(row.support))banks.get(row.support).push(row);
  });
  if(summary.counts.reduce((a,b)=>a+b,0)!==60217)throw Error('Wrong native signed bank.');
  return banks;
}
export function census() {
  const whole=nativeRows([6]).get(6),open=read('d108-finite-packing-two.json').remaining_necessary_d108;
  const records=[];
  for (const id of [1379,1380,2748]) {
    const {E,allowed}=modelState(id);
    const initial=E.check(null,allowed,[],[],nativeSupportScreen([whole],{withIds:true}));
    if(initial.terminal||!initial.native)throw Error('Unexpected frozen root.');
    const rootids=new Set(initial.native.survivorIds[0]),small=whole.filter(m=>rootids.has(m.id));
    const screen=nativeSupportScreen([small],{withIds:true});
    const paths=[];
    for(const t of open) {
      const result=E.check(null,allowed,[],[[108,t]],screen);
      const rows=result.terminal?[]:result.native.survivorIds[0],cases=[];
      for(const mid of rows) {
        const m=small.find(m=>m.id===mid);
        const q=E.check(null,allowed,[],[[108,t],...m.cells],screen);
        cases.push([mid,q.terminal,q.points.length,q.best?.[1]?.length??null]);
      }
      paths.push({t,initial:result.terminal||null,models:rows,children:cases});
    }
    records.push({id,rootIds:[...rootids],paths});
  }
  return records;
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  if(process.argv.length!==3)throw Error('Usage: node census-native-marked-62.mjs OUTPUT.json');
  writeFileSync(process.argv[2],JSON.stringify(census())+'\n');
}
