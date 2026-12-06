/** Enumerate the original left-hand selections implicitly, retaining every
 * right-hand census word which survives the original crossing progressions. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {matrixColumns} from './matrix_cover.mjs';

function implicitMatrix(population,bank,capacity,width=23) {
  assert(width===20 || width===23);
  const limits=Array.from({length:46},(_,n)=>(1n<<BigInt(n))-1n);
  const lowerRules=Array.from({length:45},(_,j)=>{
    const rows=[];
    for(let d=1;j-d>=0&&j+2*d<45;d++)rows.push([(1n<<BigInt(j+d))|(1n<<BigInt(j+2*d)),1n<<BigInt(j-d)]);
    return rows;
  });
  let nodes=0,ops=0,unions=0,closedGeometry=0,closedRank=0,mandatory=0,largest=0;
  const histogram=Array.from({length:46},()=>[0,0]);
  function search(j,mask,occupied,bans,need,candidates){
    nodes++;largest=Math.max(largest,44-j);
    if(!candidates){closedGeometry++;histogram[44-j][0]++;return;}
    if(need===0){
      const rightId=(candidates&-candidates).toString(2).length-1;
      throw Error('feasible physical pair: '+mask+','+rightId);
    }
    const available=limits[j+1]&~bans;
    let room;
    if(width===23){
      if(j<23)room=capacity[Number(available)];
      else{const n=j+1-23;room=capacity[Number(available&limits[n])]+capacity[Number(available>>BigInt(n))];}
    }else{
      function partition(start,len) {
        if(!len)return 0;
        const take=Math.min(20,len);
        return capacity[Number((available>>BigInt(start))&limits[take])]+partition(start+take,len-take);
      }
      room=partition(0,j+1);
      if(j>=20){const rem=(j+1)%20||20;room=Math.min(room,capacity[Number(available&limits[rem])]+partition(rem,j+1-rem));}
    }
    if(room<need){closedRank++;histogram[44-j][1]++;return;}
    const bit=1n<<BigInt(j);
    search(j-1,mask,occupied,bans,need,candidates);
    if(!(bans&bit)){
      const next=mask+2**j,lo=next|0,hi=Math.floor(next/2**32),selected=occupied|bit;
      let survive=candidates,blocked=bans;
      for(const [l,h,bad] of bank.rules[j])if((l&lo)===l&&(h&hi)===h){
        ops++;survive&=~bad;if(!survive)break;
      }
      if(survive)for(const [prior,below] of lowerRules[j])if((selected&prior)===prior){blocked|=below;unions++;}
      search(j-1,next,selected,blocked,need-1,survive);
    }else mandatory++;
  }
  search(44,0,0n,0n,population,bank.all);
  return {left_demand:population,nodes,crossing_intersections:ops,internal_bans:unions,
    leaves_without_right:closedGeometry,leaves_below_left_demand:closedRank,banned_left_sites:mandatory,
    maximum_depth:largest,leaves_per_depth:histogram};
}
export {implicitMatrix};
export function replay(demand){
  assert([19,20,21,22].includes(demand));
  const words=[];physicalWords(22,w=>words.push(w));assert.equal(words.length,265779);
  const result=implicitMatrix(demand,matrixColumns(words),exactCap23());
  const saved=JSON.parse(readFileSync(new URL('matrix/implicit-right22.json',import.meta.url)));
  assert.deepEqual(result,saved[demand]);return result;
}
export function replay21(k){
  assert(Number.isInteger(k) && k>=0 && k<32);
  const n=8281508,a=Math.floor(k*n/32),b=Math.floor((k+1)*n/32);
  const subset=new Float64Array(b-a);let i=0;
  physicalWords(21,w=>{if(i>=a && i<b)subset[i-a]=w;i++;});assert.equal(i,n);
  const result=implicitMatrix(20,matrixColumns(subset),exactCap23());
  result.range=[a,b];result.first=subset[0];result.last=subset[subset.length-1];
  const saved=JSON.parse(readFileSync(new URL('matrix/implicit-right21.json',import.meta.url)));
  assert.deepEqual(result,saved.shards[k]);return result;
}
if(process.argv[1]===fileURLToPath(import.meta.url))
  console.log(JSON.stringify(process.argv[2]==='right21'?replay21(Number(process.argv[3])):replay(Number(process.argv[2]))));
