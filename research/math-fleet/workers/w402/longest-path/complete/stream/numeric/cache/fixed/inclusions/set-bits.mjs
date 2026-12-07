import {readFileSync} from 'node:fs';
import {verifyDirect} from '../../../../../direct/verify.mjs';
import {unpackWire} from '../../../../../direct/packed/wire.mjs';
import {expandBank} from '../../../../../direct/packed/permutations.mjs';
export function comparePacked(order,wire,bank,walk) {
  const result={order,copies:0,packedIdentity:0,positiveImages:0,vertexRows:0,sourceSetBits:0,
    boundFailures:0,collisionFailures:0,edgeFailures:0,badMarks:0,truncatedRows:0,negativeRows:0};
  const matrix=rows=>rows.reduce((a,r,i)=>a|(BigInt(r)<<BigInt(22*i)),0n);
  function positive(rows,mark,target,tm,image) {
    if(new Set(image).size!==image.length)return false;
    for(let i=0;i<rows.length;i++){
      const a=image[i];
      if(a<0||a>=target.length||Boolean(mark&(1<<i))&&!Boolean(tm&(1<<a)))return false;
      let bits=rows[i],fuel=22;
      while(fuel-- && bits) {
        const j=31-Math.clz32(bits);
        if(!(target[a]&(1<<image[j])))return false;
        bits^=1<<j;
      }
      if(bits)return false;
    }
    return true;
  }
  function visit(id,prev,old,sm,current,marks,image) {
    const edges=matrix(old), target=matrix(current);
    if(old.length<=current.length && (edges&target)===edges && (sm&marks)===sm)result.packedIdentity++;
    else {
      result.positiveImages++;
      for(const row of old){result.vertexRows++;for(let x=row;x;x&=x-1)result.sourceSetBits++;}
    }
    if(!positive(old,sm,current,marks,image))throw Error('rejected genuine embedding');
    result.copies++;
    const bound=image.slice();bound[0]=current.length;
    if(positive(old,sm,current,marks,bound))throw Error('out-of-range image accepted');
    result.boundFailures++;
    const duplicate=image.slice();duplicate[1]=duplicate[0];
    if(positive(old,sm,current,marks,duplicate))throw Error('collision accepted');
    result.collisionFailures++;
    const i=old.findIndex(r=>r!==0);
    if(i!==-1){const j=31-Math.clz32(old[i]), bad=current.slice();bad[image[i]]&=~(1<<image[j]);
      if(positive(old,sm,bad,marks,image))throw Error('missing directed edge accepted');
      result.edgeFailures++;
    }
    if(sm){const v=31-Math.clz32(sm);
      if(positive(old,sm,current,marks&~(1<<image[v]),image))throw Error('missing degree mark accepted');
      result.badMarks++;
    }
    for(const row of old)if(row){
      let rest=row,fuel=0;for(let x=row;x;x&=x-1)fuel++;
      for(let k=1;k<fuel;k++)rest^=1<<(31-Math.clz32(rest));
      if(!rest)throw Error('insufficient row budget accepted');
      result.truncatedRows++;
      result.negativeRows+=fuel;
    }
  }
  const original=walk(order,wire,bank,{reuse:visit});
  if(result.copies!==original.embeddings||result.copies!==result.packedIdentity+result.positiveImages)throw Error('embedding census disagreement');
  return result;
}

const orders=[];for(let n=3;n<=21;n++){
 const p=JSON.parse(readFileSync(new URL('../../../../../direct/packed/order'+String(n).padStart(2,'0')+'.json',import.meta.url)));
 const original=comparePacked(n,unpackWire(Buffer.from(p.wire,'base64')),expandBank(n,Buffer.from(p.bank,'base64')),verifyDirect);
 orders.push(original);
}
const expected=JSON.parse(readFileSync(new URL('./set-bits.json',import.meta.url)));if(JSON.stringify(orders)!==JSON.stringify(expected.orders))throw Error('frozen original order profiles differ');
console.log(JSON.stringify(orders,null,2));
