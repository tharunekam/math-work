import fs from 'node:fs';
import crypto from 'node:crypto';

const sha = bytes => crypto.createHash('sha256').update(bytes).digest('hex');
const prefix = [[1,0],[7,0],[5,0],[11,0],[1,1],[5,2]];
const schemes = prefix.slice();
for (const a of [1,5,7,11]) for (let b=0;b<12;b++) {
  if (!schemes.some(v=>v[0]===a&&v[1]===b)) schemes.push([a,b]);
}
const orders=schemes.map(([a,b])=>Array.from({length:12},(_,i)=>(a*i+b)%12));
orders.push([1,5,4,7,3,6,8,9,2,0,10,11]);

function completed(large) {
  const rows=large.slice();
  for(let hi=1;hi<13;hi++)for(let lo=0;lo<hi;lo++){
    const pair=(1<<hi)|(1<<lo);
    if(!large.some(m=>(m&pair)===pair))rows.push(pair);
  }
  return rows;
}
function bits(n){let c=0;for(;n;n&=n-1)c++;return c;}
function paint(ordinary,priority){
  const slots=ordinary.map(mask=>({mask,domain:4095^(mask&4095),free:12-bits(mask&4095),color:12}));
  for(let i=0;i<slots.length;i++){
    let pick;
    for(const s of slots)if(s.color===12&&(!pick||s.free<pick.free))pick=s;
    if(!pick||!pick.free)return null;
    const c=priority.find(c=>pick.domain&(1<<c));
    if(c===undefined)throw Error('inconsistent domain');
    pick.color=c;
    for(const s of slots)if(s.color===12&&(s.mask&pick.mask)&&(s.domain&(1<<c))){
      s.domain^=1<<c; s.free--;
    }
  }
  return slots.map(s=>s.color).concat(Array.from({length:12},(_,i)=>i));
}
function audit(blocks,colors){
  let overlap=0;
  const points=new Uint8Array(169),seen=new Uint16Array(13);
  if(new Set(blocks).size!==blocks.length)throw Error('repeated block');
  for(let i=0;i<blocks.length;i++){
    const m=blocks[i],c=colors[i];
    if(!Number.isInteger(c)||c<0||c>=12)throw Error('not twelve colors');
    for(let j=0;j<i;j++)if(m&blocks[j]){overlap++;if(c===colors[j])throw Error('block collision');}
    for(let hi=0;hi<13;hi++)if(m&(1<<hi)){
      if(seen[hi]&(1<<c))throw Error('per-site conflict');
      seen[hi]|=1<<c;
      for(let lo=0;lo<hi;lo++)if(m&(1<<lo))points[13*hi+lo]++;
    }
  }
  for(let hi=0;hi<13;hi++)for(let lo=0;lo<hi;lo++)if(points[13*hi+lo]!==1)throw Error('point pair multiplicity');
  return overlap;
}
const [packet,receipt,name,output]=process.argv.slice(2);
const recorded=JSON.parse(fs.readFileSync(receipt));
const manifest=JSON.parse(fs.readFileSync(packet+'/manifest.json'))[name],rank=Number(name);
const source=Buffer.concat(manifest.parts.map(p=>{
  const b=fs.readFileSync(packet+'/'+p.name);
  if(sha(b)!==p.sha256)throw Error('packet digest');
  return b;
}));
if(sha(source)!==manifest.sha256)throw Error('combined model digest');
const expected=recorded.ranks[name];
const counts=Array(49).fill(0),groups=[],selectors=[],words=[];
let physical=0,pairs=0;
for(let i=0;i<expected.geometries;i++){
  const original=[];
  for(let j=0;j<rank;j++){
    const bit=j*12,offset=i*manifest.width+(bit>>3);
    original.push((source.readUInt16LE(offset)>>(bit&7))&4095);
  }
  const blocks=completed(original.slice().sort((a,b)=>a-b)),ordinary=blocks.slice(0,-12);
  if(blocks.slice(-12).some((m,j)=>m!==((1<<12)|(1<<j))))throw Error('expected spokes');
  let colors,index;
  for(index=0;index<orders.length;index++){colors=paint(ordinary,orders[index]);if(colors)break;}
  if(!colors)throw Error('exhausted priorities');
  selectors.push(index);counts[index]++;
  physical+=blocks.length;pairs+=audit(blocks,colors);
  let word=0n;
  for(let j=colors.length-1;j>=0;j--)word=(word<<4n)+BigInt(colors[j]);
  words.push(word.toString(16));
  if(words.length===1000||i===expected.geometries-1){groups.push(sha(words.join('\n')+'\n'));words.length=0;}
}
if(JSON.stringify(groups)!==JSON.stringify(expected.color_chunk_sha256)||physical!==expected.physical_assignments||
   pairs!==expected.intersecting_pairs||JSON.stringify(counts)!==JSON.stringify(expected.priority_uses))
  throw Error('original replay disagrees');
fs.mkdirSync(output,{recursive:true});
fs.writeFileSync(output+'/rank-'+rank+'-selectors.bin',Buffer.from(selectors));
fs.writeFileSync(output+'/rank-'+rank+'.json',JSON.stringify({rank,geometries:selectors.length,physical,intersections:pairs,
  source_sha256:sha(source),selectors_sha256:sha(Buffer.from(selectors)),code_ledger_sha256:sha(groups.join('\n')+'\n')},null,2)+'\n');
console.log(rank,selectors.length,physical,pairs);
