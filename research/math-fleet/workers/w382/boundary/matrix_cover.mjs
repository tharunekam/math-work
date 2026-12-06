/** Classify physical pairs by adding one original left-hand site at a time. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';

function matrixColumns(words, rightWidth=45) {
  const span=Math.ceil(words.length/32);
  const columns=Array.from({length:45},()=>new Uint32Array(span));
  for(let i=0;i<words.length;i++){
    const mark=1<<(i&31),panel=i>>>5;
    let lo=words[i]|0,hi=Math.floor(words[i]/2**32);
    while(lo){const bit=lo&-lo;columns[31-Math.clz32(bit)][panel]|=mark;lo^=bit;}
    while(hi){const bit=hi&-hi;columns[32+31-Math.clz32(bit)][panel]|=mark;hi^=bit;}
  }
  function integer(a){let s='';for(let j=a.length-1;j>=0;j--)s+=a[j].toString(16).padStart(8,'0');return BigInt('0x'+(s||'0'));}
  const packed=columns.map(integer);
  const all=(1n<<BigInt(words.length))-1n;
  const rules=Array.from({length:45},()=>[]);
  for(let d=1;3*d<90;d++)for(let a=0;a<45&&a+3*d<90;a++){
    const row=[a,a+d,a+2*d,a+3*d];
    if(row[3]<45 || row[3]>=45+rightWidth)continue;
    let lo=0,hi=0,bad=all;
    for(const j of row){
      if(j<32)lo|=1<<j;
      else if(j<45)hi|=1<<(j-32);
      else bad&=packed[j-45];
    }
    if(bad)rules[a].push([lo,hi,bad]);
  }
  return {all,rules,col:packed};
}
function matrixCover(words,bank,limit=45,offset=0) {
  const closed=[],remaining=[],depths=Array(46).fill(0);
  let nodes=0,operations=0,covered=0,unclosed=0;
  const {all,rules}=bank;
  function visit(start,stop,depth,mask,possible){
    nodes++;
    if(!possible){closed.push([mask,depth,offset+start,stop-start]);depths[depth]+=stop-start;covered+=stop-start;return;}
    if(depth===limit){
      const pos=(possible&-possible).toString(2).length-1;
      remaining.push([mask,depth,offset+start,stop-start,pos]);unclosed+=stop-start;return;
    }
    const j=44-depth,cut=mask+2**j;
    let low=start,high=stop;
    while(low<high){const pivot=Math.floor((low+high)/2);if(words[pivot]<cut)low=pivot+1;else high=pivot;}
    if(start<low)visit(start,low,depth+1,mask,possible);
    if(low<stop){
      let candidates=possible;
      const lo=cut|0,hi=Math.floor(cut/2**32);
      for(const [a,b,excluded] of rules[j])if((lo&a)===a&&(hi&b)===b){
        operations++;candidates&=~excluded;if(!candidates)break;
      }
      visit(low,stop,depth+1,cut,candidates);
    }
  }
  if(words.length)visit(0,words.length,0,0,all);
  if(covered+unclosed!==words.length)throw Error('partition failed');
  return {depth_limit:limit,physical:words.length,nodes,operations,covered,unclosed,depths,closed,remaining};
}
export {matrixColumns,matrixCover};
export function verify(leftPopulation) {
  assert([21,22].includes(leftPopulation));
  const left=new Float64Array(leftPopulation===21?8281508:265779);
  let seen=0;physicalWords(leftPopulation,w=>left[seen++]=w);assert.equal(seen,left.length);left.sort();
  const right=[];physicalWords(22,w=>right.push(w));assert.equal(right.length,265779);
  const result=matrixCover(left,matrixColumns(right),45);
  const original=JSON.parse(readFileSync(new URL('matrix/left'+leftPopulation+'-right22.json',import.meta.url)));
  assert.deepEqual(result,original);assert.equal(result.unclosed,0);
  return {left_population:leftPopulation,right_population:22,covered:result.covered,
    terminal_prefixes:result.closed.length,branch_nodes:result.nodes,last_depth:result.depths.findLastIndex(Boolean)};
}
if(process.argv[1]===fileURLToPath(import.meta.url))console.log(JSON.stringify(verify(Number(process.argv[2]))));
