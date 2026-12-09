import fs from "node:fs";
import crypto from "node:crypto";

const sha = bytes => crypto.createHash("sha256").update(bytes).digest("hex");
const size = new Uint8Array(4096);
for (let mask = 1; mask < size.length; mask++) size[mask] = 1 + size[mask & (mask-1)];

function setup(large) {
  const full = large.slice().sort((a,b) => a-b);
  for (let hi=1; hi<12; hi++) for (let lo=0; lo<hi; lo++) {
    const pair = (1<<hi) | (1<<lo);
    if (!large.some(mask => (mask & pair) === pair)) full.push(pair);
  }
  const d = full.map(mask => 4095 ^ mask);
  const adj = full.map((mask,i) => full.flatMap((other,j) => i!==j && (mask & other) ? [j] : []));
  return {n:full.length, full, d, adj};
}

// An ordinary block cannot use the label of any spoke it meets.
function repair(g, order) {
  const assigned = new Uint8Array(g.n).fill(12);
  const domains = new Uint16Array(g.n);
  let swaps = 0, flips = 0;
  for (let round=0; round<g.n; round++) {
    let worst = -1, min = 13;
    for (let i=0; i<g.n; i++) {
      if (assigned[i] !== 12) continue;
      let available = g.d[i];
      for (const j of g.adj[i]) if (assigned[j] < 12) available &= ~(1<<assigned[j]);
      domains[i] = available;
      const count = size[available];
      if (count < min) { min = count; worst = i; }
    }
    if (min > 0) {
      assigned[worst] = order.find(c => domains[worst] & (1<<c));
      continue;
    }
    const adjacent = new Uint8Array(g.n);
    for (const neighbor of g.adj[worst]) adjacent[neighbor] = 1;
    let extended = false;
    for (const c of order) {
      if (!(g.d[worst] & (1<<c))) continue;
      const blockers = g.adj[worst].filter(j => assigned[j] === c);
      for (const alternate of order) {
        if (alternate === c) continue;
        // Take every two-color component meeting a neighbor using c.
        const reached = new Uint8Array(g.n);
        const component = blockers.slice();
        for (const j of component) reached[j] = 1;
        let valid = true;
        for (let at=0; at<component.length && valid; at++) {
          const j = component[at];
          const next = assigned[j] === c ? alternate : c;
          if (!(g.d[j] & (1<<next)) || (adjacent[j] && next === c)) {
            valid = false;
            break;
          }
          for (const z of g.adj[j]) if (!reached[z] && assigned[z] === next) {
            reached[z] = 1;
            component.push(z);
          }
        }
        if (!valid) continue;
        for (const j of component) assigned[j] = assigned[j] === c ? alternate : c;
        assigned[worst] = c;
        swaps++;
        flips += component.length;
        extended = true;
        break;
      }
      if (extended) break;
    }
    if (!extended) return [false, swaps, flips];
  }
  return [true, swaps, flips, Array.from(assigned)];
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
const priorities=[Array.from({length:12},(_,i)=>i),[10,5,1,8,0,4,9,2,7,11,6,3]];
const [packet,rankString,output]=process.argv.slice(2),rank=Number(rankString);
const spec=JSON.parse(fs.readFileSync(packet+'/manifest.json','utf8'))[rankString];
const data=Buffer.concat(spec.parts.map(p=>{const b=fs.readFileSync(packet+'/'+p.name);if(sha(b)!==p.sha256)throw Error('source checksum');return b;}));
if(sha(data)!==spec.sha256)throw Error('source packet');
function unpackAt(data,n,idx){const width=(12*n+7)>>3,base=idx*width,g=[];for(let j=0;j<n;j++){const bit=12*j,byte=base+(bit>>3);g.push(((data[byte]|data[byte+1]<<8)>>(bit&7))&4095);}return g;}
const n=spec.original.models,counts=[0,0],swaps=[0,0],flips=[0,0],words=[],chunks=[],spokes=Array.from({length:12},(_,i)=>(1<<12)|(1<<i));
let pairs=0,colors=0;
for(let i=0;i<n;i++){
 const rows=unpackAt(data,rank,i),g=setup(rows);
 let success=false;
 for(const [j,order] of priorities.entries()){
   const [ok,ks,vs,assign]=repair(g,order);
   if(!ok)continue;
   const physical=g.full.concat(spokes),digits=assign.concat(priorities[0]);
   pairs+=audit(physical,digits);colors+=digits.length;
   swaps[j]+=ks;flips[j]+=vs;counts[j]++;
   words.push(digits.slice().reverse().map(c=>c.toString(16)).join(''));success=true;break;
 }
 if(!success)throw Error('no coloring at '+i);
 if(words.length===1000||i+1===n){chunks.push(sha(words.join('\n')+'\n'));words.length=0;}
}
const result={rank,models:n,physical_assignments:colors,intersecting_pairs:pairs,underlying_point_pairs:n*78,orders:counts,successful_interchanges:swaps,recolored_blocks:flips,physical_color_chunks:chunks,color_ledger_sha256:sha(chunks.join('\n')+'\n')};
fs.writeFileSync(output,JSON.stringify(result,null,2)+'\n');console.log(JSON.stringify({...result,physical_color_chunks:chunks.length}));
