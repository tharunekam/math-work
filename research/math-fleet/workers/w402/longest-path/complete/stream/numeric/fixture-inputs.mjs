import {mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {verifyDirect} from '../../direct/verify.mjs';
import {unpackWire} from '../../direct/packed/wire.mjs';
import {expandBank} from '../../direct/packed/permutations.mjs';
import {endpointCode,endpointDecode,mapRank,rotations} from './conditioned.mjs';
export function physicalFixtures(n,wire,bank,walk){
 const picks=new Map();
 function record(key, merit, goal){
   const prior=picks.get(key);if(!prior || merit>prior.merit)picks.set(key,{merit,goal});
 }
 const graph=(rows,marks)=>'(⟨['+rows.join(',')+'], '+marks+'⟩ : SmallGraph)';
 const list=xs=>'['+xs.join(',')+']';
 const rowWord=xs=>xs.reduceRight((v,k)=>(v<<5n)+BigInt(k),0n);
 walk(n,wire,bank,{
   reuse(i,j,old,oldMarks,current,marks,image){
     const {code}=mapRank(n,old,oldMarks,current,marks,image);
     const restored=mapRank(n,old,oldMarks,current,marks,null,code);
     if(!restored.assigned.every((x,k)=>x===image[k]))throw Error('fixture map');
     record('map',Number(code),'imageWord '+graph(old,oldMarks)+' '+graph(current,marks)+' '+n+' '+(code+2n)+' = 0x'+rowWord(image).toString(16));
   },
   pivot(i,u,rows,marks,paths){
     if(!paths.length)return;
     if(u<n){
       const code=endpointCode(rows,n,u),p=endpointDecode(rows,n,u,code);
       record('inside',Number(code),'selectPath '+graph(rows,marks)+' '+u+' 128 '+code+' (List.range '+n+') = '+list(p));
     }else{
       const lookup=new Map();rotations(rows,n,512,(p,c)=>{lookup.set(p.join(','),c);return false;});
       for(const [k,p] of paths.entries()){
         const code=lookup.get(p.join(','));if(code===undefined)throw Error('outside fixture');
         record('outside'+k,Number(code),'absolutePath '+graph(rows,marks)+' 128 '+code+' (List.range '+n+') = '+list(p));
       }
     }
   }
 });
 const tag=String(n).padStart(2,'0'),ns='W402.LongestPath.Adaptive.Test'+tag;
 const decls=[...picks].map(([key,entry])=>['physical_'+key,entry.goal]);
 return 'import NumericGeometry\n\nnamespace '+ns+'\n\n'+decls.map(([name,goal])=>'set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\ntheorem '+name+' : '+goal+' := by decide +kernel').join('\n\n')+'\n\nend '+ns+'\n\n'+decls.map(([name])=>'#print axioms '+ns+'.'+name).join('\n')+'\n';
}

const orders=[3,6,10,12,14,15,16,17,18,19,20,21], modules=[];
for(const n of orders){
  const tag=String(n).padStart(2,'0'),p=JSON.parse(readFileSync(new URL('../../direct/packed/order'+tag+'.json',import.meta.url)));
  const src=physicalFixtures(n,unpackWire(Buffer.from(p.wire,'base64')),expandBank(n,Buffer.from(p.bank,'base64')),verifyDirect);
  modules.push(src.replace(/^import NumericGeometry\n\s*/,'').trim());
}
const source='import NumericGeometry\n\n'+modules.join('\n\n')+'\n';
if(readFileSync(new URL('./PhysicalFixtures.lean',import.meta.url),'utf8')!==source)throw Error('physical fixture reconstruction mismatch');
