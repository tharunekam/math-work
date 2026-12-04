import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import fs from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { deflateSync } from "node:zlib";

const side = 33;
const digest = data => createHash("sha256").update(data).digest("hex");
const orient = [0, 2];

function readMasks(path, hash) {
  const bytes = fs.readFileSync(path);
  assert.equal(digest(bytes), hash);
  return JSON.parse(bytes);
}

function cornerSets(masks) {
  const membership = Array(256).fill(0n);
  masks.forEach((cells, i) => {
    for (const [r,c] of cells) {
      assert(Number.isInteger(r) && r >= 0 && r < 16 && Number.isInteger(c) && c >= 0 && c < 16);
      membership[16*r+c] |= 1n << BigInt(i);
    }
  });
  const full = (1n << BigInt(masks.length)) - 1n;
  assert(membership.every(v => v !== full));
  const pairs = [], triples = [];
  for (let i = 0; i < 256; i++) {
    for (let j = i+1; j < 256; j++) {
      const missing = full & ~(membership[i] | membership[j]);
      if (missing === 0n) pairs.push([i,j]);
      for (let k = j+1; k < 256; k++)
        if ((membership[k] & missing) === missing) triples.push([i,j,k]);
    }
  }
  return {pairs, triples};
}

function coordinates(ids, reflect) {
  return ids.map(i => [Math.floor(i/16), reflect ? 32-i%16 : i%16]);
}

function profiles(corners) {
  const four=[], five=[];
  for (const left of corners.pairs) {
    for (const right of corners.pairs) {
      const fixed=[...coordinates(left,false),...coordinates(right,true)];
      four.push(fixed);
      for (let r=0;r<16;r++) five.push([...fixed,[r,16]]);
    }
  }
  for (const left of corners.pairs)
    for (const right of corners.triples)
      five.push([...coordinates(left,false),...coordinates(right,true)]);
  return {four,five};
}

function targets(height, holes) {
  const full = (1 << height)-1;
  const required = Array(side).fill(full);
  for (const [r,c] of holes) if (r < height) required[c] &= ~(1 << r);
  return required;
}

class Strip {
  constructor(height) {
    this.height=height;
    this.full=(1 << height)-1;
    this.base=1 << (height+2);
    // A group comprises all placements with a common anchor column.
    // Its three occupied-column masks retain the two rows of overhang.
    const groups=[[0,0,0]];
    for (let r=0;r<height;r++) for (const a of orient) for (const b of orient) {
      const tile=[0,0,0];
      for (let j=0;j<3;j++) tile[j] |= 1 << (r+a);
      for (let i=0;i<3;i++) tile[b] |= 1 << (r+i);
      const n=groups.length;
      for (let j=0;j<n;j++) {
        const [x,y,z]=groups[j];
        if (!((x&tile[0]) | (y&tile[1]) | (z&tile[2])))
          groups.push([x|tile[0],y|tile[1],z|tile[2]]);
      }
    }
    const unique=new Map();
    for (const g of groups) unique.set(g.join(),g);
    this.groupCount=unique.size;
    this.byFirst=new Map();
    for (const g of unique.values()) {
      const first=g[0]&this.full;
      if (!this.byFirst.has(first)) this.byFirst.set(first,[]);
      this.byFirst.get(first).push(g);
    }
  }

  moves(target, tail, state, visit) {
    const u=state%this.base, v=Math.floor(state/this.base);
    if ((u&this.full)&~target) return;
    const groups=tail ? [[0,0,0]] : (this.byFirst.get(target&~u) ?? []);
    for (const [x,y,z] of groups) {
      if ((u&x) || (v&y) || ((u|x)&this.full)!==target) continue;
      visit((v|y)+this.base*z,(u|x)>>this.height);
    }
  }

  filter(candidates, holes) {
    // Intern reachable state sets so candidates sharing a prefix reuse transitions.
    const states=[[0],[]], names=new Map([["0",0],["",1]]), cache=new Map();
    let peak=1;
    const step=(id,target,tail)=>{
      const key=(id*(this.full+1)+target)*2+Number(tail);
      if (cache.has(key)) return cache.get(key);
      const next=new Set();
      for (const s of states[id]) this.moves(target,tail,s,n=>next.add(n));
      const seq=[...next].sort((a,b)=>a-b), name=seq.join();
      let value=names.get(name);
      if (value===undefined) {
        value=states.length;
        names.set(name,value); states.push(seq);
        peak=Math.max(peak,seq.length);
      }
      cache.set(key,value);
      return value;
    };
    const keep=[];
    for (const index of candidates) {
      let id=0;
      const cols=targets(this.height,holes[index]);
      for (let j=0;j<side && id!==1;j++) id=step(id,cols[j],j>=side-2);
      if (id!==1) { assert.equal(id,0); keep.push(index); }
    }
    return {keep,groups:this.groupCount,peak,distinct_sets:states.length,transitions:cache.size};
  }

  interfaces(holes) {
    const req=targets(this.height,holes), forward=[new Set([0])], backward=Array(side+1);
    for (let j=0;j<side;j++) {
      const next=new Set();
      for (const s of forward[j]) this.moves(req[j],j>=side-2,s,n=>next.add(n));
      forward.push(next);
    }
    assert(forward[side].has(0));
    backward[side]=new Set([0]);
    let viableTransitions=0;
    for (let j=side-1;j>=0;j--) {
      const live=new Set();
      for (const s of forward[j]) this.moves(req[j],j>=side-2,s,n=>{
        if (backward[j+1].has(n)) {live.add(s); viableTransitions++;}
      });
      backward[j]=live;
    }
    let active=new Map([[0,new Set([0n])]]), prefixPeak=1;
    for (let j=0;j<side;j++) {
      const next=new Map();
      for (const [state,prefixes] of active) this.moves(req[j],j>=side-2,state,(n,bits)=>{
        if (!backward[j+1].has(n)) return;
        const m=(BigInt(bits&1)<<BigInt(j)) | (BigInt((bits>>1)&1)<<BigInt(33+j));
        if (!next.has(n)) next.set(n,new Set());
        for (const p of prefixes) next.get(n).add(m|p);
      });
      active=next;
      prefixPeak=Math.max(prefixPeak,[...active.values()].reduce((n,s)=>n+s.size,0));
    }
    assert.equal(active.size,1);
    const masks=[...active.get(0)].map(x=>x.toString(16).padStart(17,"0")).sort();
    return {holes,masks,forward_counts:forward.map(s=>s.size),viable_counts:backward.map(s=>s.size),
            viable_transitions:viableTransitions,prefix_peak:prefixPeak};
  }
}

function reflect(mask) {
  const x=BigInt("0x"+mask); let y=0n;
  for (let r=0;r<2;r++) for (let c=0;c<33;c++)
    if ((x>>BigInt(33*r+c))&1n) y |= 1n<<BigInt(33*r+32-c);
  return y.toString(16).padStart(17,"0");
}

function comparison(direct, path) {
  const bytes=fs.readFileSync(path);
  assert.equal(digest(bytes),"efd6f4c6fd4b2c56cf615f24765d6a8b11b67d7aded90e77a33cff5d4f3353ef");
  const expected=Array.from({length:6},()=>new Set());
  for (const line of bytes.toString().trim().split("\n")) {
    const [mask,refs]=line.split(" ");
    for (const id of refs.split(",")) expected[Number(id.split(":")[0])].add(mask);
  }
  const matched=new Set();
  for (const entry of direct) {
    const matches=[];
    for (let i=0;i<6;i++) for (const flip of [false,true])
      if (expected[i].size===entry.masks.length && entry.masks.every(x=>expected[i].has(flip?reflect(x):x)))
        matches.push([i,flip]);
    assert.equal(matches.length,1);
    entry.archive_case=matches[0][0]; entry.flip_to_archive=matches[0][1]; matched.add(entry.archive_case);
  }
  assert.equal(matched.size,6);
}

function eliminatedVector(indices, previous, depth, values) {
  const kept=new Set(indices);
  for (const i of previous) if (!kept.has(i)) values[i]=depth;
}

function main(oldPath,liftPath,referencePath,output) {
  const old=readMasks(oldPath,"2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662");
  const lifted=readMasks(liftPath,"af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754");
  const sets=cornerSets([...old,...lifted]), p=profiles(sets);
  assert.deepEqual(sets.pairs,[[0,2],[0,32],[3,50],[35,48]]);
  assert.equal(sets.triples.length,3372);
  assert.equal(p.five.length,13744);
  let four=p.four.map((_,i)=>i), five=p.five.map((_,i)=>i);
  const fourFirst=Buffer.alloc(four.length,17),fiveFirst=Buffer.alloc(five.length,17);
  const history=[], direct=[];
  for (let k=1;k<=16;k++) {
    const strip=new Strip(k), checkpoint={depth:k};
    if (four.length) {
      const {keep,...stats}=strip.filter(four,p.four);
      eliminatedVector(keep,four,k,fourFirst);four=keep;
      checkpoint.at_most_four={...stats,remaining:four.length};
    }
    const {keep,...stats}=strip.filter(five,p.five);
    eliminatedVector(keep,five,k,fiveFirst); five=keep;
    checkpoint.five={...stats,remaining:five.length};history.push(checkpoint);
    if (k===16) for (const i of five) direct.push(strip.interfaces(p.five[i]));
  }
  assert.equal(four.length,0);assert.equal(five.length,6);
  // Only here, after generating all physical interfaces, read the archive table.
  comparison(direct,referencePath);
  const result={side:33,ordering:"four: pair-left, pair-right. five: pair-left,pair-right,spine-row then pair-left,triple-right. Local IDs 16*r+c, lexicographic.",
    corner_pairs:sets.pairs,corner_triples:sets.triples.length,initial_four:p.four.length,initial_five:p.five.length,
    first_rejected_depth_encoding:"zlib-compressed byte vector, base64; depth17 means accepted through16",
    four_first_rejected:deflateSync(fourFirst).toString("base64"),five_first_rejected:deflateSync(fiveFirst).toString("base64"),
    history,direct,interfaces:direct.reduce((n,x)=>n+x.masks.length,0)};
  assert.equal(result.interfaces,299);
  fs.writeFileSync(output,JSON.stringify(result)+"\n");
  console.log(JSON.stringify({four:four.length,five:five.length,interfaces:result.interfaces,
     output_sha256:digest(fs.readFileSync(output)),depth_counts:history.map(v=>v.five.remaining)}));
}
export { Strip, cornerSets, coordinates, digest, readMasks };
if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main(...process.argv.slice(2));
