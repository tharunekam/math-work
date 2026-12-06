/** Check the original two-half obstruction on every physical 21-point left selection. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {maskCapacities} from './catalogue_search.mjs';
import {physicalWords} from './physical_words.mjs';
import {numericTriple} from '../boundary/prefix_maxima.mjs';

function suffixSearch(caps,rank,initialBan) {
  const lowEnd=2**32, field=2**20, low=field-1;
  const pow=Array.from({length:46},(_,j)=>2**j);
  const rules=Array.from({length:45},(_,j)=>{
    const row=[];
    for(let d=1;2*d<=45+j && j+d<45;d++){
      let leftLow=0,leftHigh=0,rightLow=0,rightHigh=0;
      for(const a of [45+j-d,45+j-2*d]){
        if(a<32)leftLow|=1<<a;
        else if(a<45)leftHigh|=1<<(a-32);
        else if(a<77)rightLow|=1<<(a-45);
        else rightHigh|=1<<(a-77);
      }
      row.push(leftLow,leftHigh,rightLow,rightHigh,j+d<32?1<<(j+d):0,j+d>=32?1<<(j+d-32):0);
    }
    return Int32Array.from(row);
  });
  let leftLow=0,leftHigh=0,nodes=0;
  function visit(p,pickedLow,pickedHigh,banLow,banHigh,need){
    nodes++;
    if(!need)return true;
    const n=45-p;
    if(caps[n]<need)return false;
    const free=Math.floor(((~banLow>>>0)+lowEnd*((~banHigh)&8191))/pow[p]);
    const a=rank[free&low];
    if(n<=20){if(a<need)return false;}
    else {
      const remainder=Math.floor(free/field);
      if(a+rank[remainder&low]+(n>40?rank[Math.floor(remainder/field)]:0)<need)return false;
      const offset=pow[n-20],end=rank[Math.floor(free/offset)],first=free%offset;
      if(n<=40){if(end+rank[first]<need)return false;}
      else {const shorter=pow[n-40];if(end+rank[Math.floor(first/shorter)]+rank[first%shorter]<need)return false;}
    }
    if(visit(p+1,pickedLow,pickedHigh,banLow,banHigh,need))return true;
    if(p<32?(banLow&(1<<p)):(banHigh&(1<<(p-32))))return false;
    const rs=rules[p];let l=banLow,h=banHigh;
    for(let q=0;q<rs.length;q+=6){
      if((leftLow&rs[q])!==rs[q] || (leftHigh&rs[q+1])!==rs[q+1] ||
          (pickedLow&rs[q+2])!==rs[q+2] || (pickedHigh&rs[q+3])!==rs[q+3])continue;
      l|=rs[q+4];h|=rs[q+5];
    }
    return visit(p+1,p<32?pickedLow|(1<<p):pickedLow,p>=32?pickedHigh|(1<<(p-32)):pickedHigh,l,h,need-1);
  }
  return (word,need)=>{
    nodes=0;leftLow=word|0;leftHigh=Math.floor(word/lowEnd);
    const exists=visit(0,0,0,initialBan(word),0,need);
    return {exists,nodes};
  };
}

const read=path=>readFileSync(new URL(path,import.meta.url));
const reference=JSON.parse(read('./fibre21-continuations.json'));
const table=read('./fibre21-continuations.tsv');
assert.equal(createHash('sha256').update(table).digest('hex'),reference.frontier_table_sha256);
const expected=table.toString('ascii').trim().split('\n').map(line=>line.split('\t').map(Number));
const scan=suffixSearch(JSON.parse(read('./maxima-through-45.json')).caps,maskCapacities(20),numericTriple());
const bins=Array.from({length:4096},()=>[0,0,0]);
let offset=0,profile=0,biggest=0,largestAt=0,visits=0;
const field=Buffer.alloc(4);
let stamp=createHash('sha256');
physicalWords(21,word=>{
  const part=reference.ranges[offset];
  assert.ok(part.first<=profile && profile<part.stop);
  const {exists,nodes}=scan(word,20);
  assert.equal(exists,false);
  const b=bins[word%4096];
  b[0]++; b[1]+=nodes; b[2]=Math.max(b[2],nodes); visits+=nodes;
  if(nodes>biggest){biggest=nodes;largestAt=word;}
  field.writeUInt32LE(nodes); stamp.update(field); profile++;
  if(profile===part.stop){
    assert.equal(stamp.digest('hex'),part.trace_sha256);
    assert.deepEqual([visits,biggest,largestAt],[part.visited,part.largest,part.largest_at]);
    stamp=createHash('sha256');offset++;visits=0;biggest=0;largestAt=0;
  }
});
assert.equal(offset,reference.ranges.length);
assert.equal(profile,reference.physical);
assert.deepEqual(bins.map((row,k)=>[k,...row]),expected);
assert.equal(bins.reduce((a,r)=>a+r[1],0),reference.right_states);
console.log(JSON.stringify({original_sites:90,left_population:21,right_demand:20,physical_halves:profile,
  right_states:reference.right_states,largest:reference.largest,survivors:0}));
