import {readFileSync} from 'node:fs';
import {verifyDirect} from '../../../../../direct/verify.mjs';
import {unpackWire} from '../../../../../direct/packed/wire.mjs';
import {expandBank} from '../../../../../direct/packed/permutations.mjs';
export function identityTrial(order, wire, bank, walk){
  const stats={order, references:0, identity:0, mirror:0, suppliedIdentity:0, suppliedMirror:0, extraMaskIdentities:0, byGeneral:0, savedRows:0, savedEdges:0};
  const pop=x=>{let s=0;while(x){s++;x&=x-1;}return s;};
  const mirror=v=>v<order ? order-1-v:v;
  const pack=rows=>rows.reduce((a,r,i)=>a|(BigInt(r) << BigInt(22*i)),0n);
  function test(i,j,old,sm,current,marks,image){
    const a=pack(old),b=pack(current),size=old.length;
    const originalId=image.every((v,k)=>v===k);
    const originalReversal=image.every((v,k)=>v===mirror(k));
    const id=size<=current.length && (a&b)===a && (sm&marks)===sm;
    const reflection=size<=current.length && old.every((row,k)=>{
      const start=mirror(k);
      if((sm&(1<<k))&&!(marks&(1<<start)))return false;
      for(let q=row;q;q&=q-1){const bit=q&-q,v=31-Math.clz32(bit);
        if(!(current[start]&(1<<mirror(v))))return false;}
      return true;
    });
    if(originalId&&!id||originalReversal&&!reflection)throw Error('lost literal map');
    stats.references++;stats.suppliedIdentity+=Number(originalId);stats.suppliedMirror+=Number(originalReversal);
    if(id){stats.identity++;stats.extraMaskIdentities+=Number(!originalId);stats.savedRows+=size;stats.savedEdges+=old.reduce((s,n)=>s+pop(n),0);}
    else if(reflection){stats.mirror++;}else stats.byGeneral++;
  }
  const original=walk(order,wire,bank,{reuse:test});
  if(original.embeddings!==stats.references||stats.references!==stats.identity+stats.mirror+stats.byGeneral)throw Error('full embedding census failed');
  return stats;
}

const orders=[];for(let n=3;n<=21;n++){
 const p=JSON.parse(readFileSync(new URL('../../../../../direct/packed/order'+String(n).padStart(2,'0')+'.json',import.meta.url)));
 const original=identityTrial(n,unpackWire(Buffer.from(p.wire,'base64')),expandBank(n,Buffer.from(p.bank,'base64')),verifyDirect);
 orders.push(original);
}
const expected=JSON.parse(readFileSync(new URL('./identity.json',import.meta.url)));if(JSON.stringify(orders)!==JSON.stringify(expected.orders))throw Error('frozen original order profiles differ');
console.log(JSON.stringify(orders,null,2));
