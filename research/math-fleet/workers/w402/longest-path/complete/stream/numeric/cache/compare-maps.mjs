import {readFileSync} from 'node:fs';
import {verifyDirect} from '../../../direct/verify.mjs';
import {unpackWire} from '../../../direct/packed/wire.mjs';
import {expandBank} from '../../../direct/packed/permutations.mjs';
// Check the full implication-by-pair predicate and a separate positive-edge
// predicate on actual graph references, including deliberate invalid variants.
export function compareMaps(order,wire,bank,walk){
 const data={order,references:0,dense_pairs:0,positive_edges:0,points:0,negative_checks:0};
 const has=(g,u,v)=>u>=0&&u<g.length&&v>=0&&v<g.length&&Boolean(g[u]&(1<<v));
 function dense(a,am,b,bm,image){
   return a.every((_,i)=>image[i]<b.length && (!(am&(1<<i)) || Boolean(bm&(1<<image[i]))) &&
     a.every((_,j)=>(image[i]!==image[j] || i===j)&&(!has(a,i,j)||has(b,image[i],image[j]))));
 }
 function sparse(a,am,b,bm,image){
   let used=0;for(const u of image){if(used&(1<<u))return false;used|=1<<u;}
   for(let i=0;i<a.length;i++){
     if(image[i]>=b.length || ((am&(1<<i)) && !(bm&(1<<image[i]))))return false;
     for(let bits=a[i];bits;bits&=bits-1)if(!has(b,image[i],image[31-Math.clz32(bits&-bits)]))return false;
   }return true;
 }
 function reuse(_i,_j,a,am,b,bm,img){
   if(!dense(a,am,b,bm,img)||!sparse(a,am,b,bm,img))throw Error('original map rejected');
   data.references++;data.dense_pairs+=a.length**2;data.points+=a.length;
   for(const row of a)for(let x=row;x;x&=x-1)data.positive_edges++;
   const duplicate=img.slice(),outside=img.slice();duplicate[1]=duplicate[0];outside[0]=b.length;
   let left=0;while(left<a.length&&!a[left])left++;if(left===a.length)throw Error('edgeless path diagram');
   const right=31-Math.clz32(a[left]&-a[left]),lost=b.slice();
   lost[img[left]]&=~(1<<img[right]); // Remove only one orientation.
   for(const [target,map]of [[b,duplicate],[b,outside],[lost,img]]){
      if(dense(a,am,target,bm,map)||sparse(a,am,target,bm,map))throw Error('invalid graph map accepted');
      data.negative_checks++;
   }
 }
 walk(order,wire,bank,{reuse,pivot(){}});return data;
}

const orders=[];for(let n=3;n<=21;n++){
 const p=JSON.parse(readFileSync(new URL('../../../direct/packed/order'+String(n).padStart(2,'0')+'.json',import.meta.url)));
 const original=compareMaps(n,unpackWire(Buffer.from(p.wire,'base64')),expandBank(n,Buffer.from(p.bank,'base64')),verifyDirect);
 orders.push(original);
}
const expected=JSON.parse(readFileSync(new URL('./map-comparison.json',import.meta.url)));if(JSON.stringify(orders)!==JSON.stringify(expected.orders))throw Error('frozen original order profiles differ');
console.log(JSON.stringify(orders,null,2));
