import assert from "node:assert/strict";
import fs from "node:fs";
import {
  width, heights, bands, missing, repeated, distinct,
  sealedBoxes, remainingPools, chamber, checkNoCover
} from "./verify.mjs";

const evidence = JSON.parse(fs.readFileSync(new URL("through-three.json", import.meta.url), "utf8"));
const capacities = new Map(evidence.capacity.map(([set, cuts]) => [set.join(), cuts]));
const chambers = new Map(evidence.chambers.map(e => [e.r.join(), e.cases]));

function mandatorySmallArea(width,height,obstacles,minLarge) {
  // Pad both open sides so every possible intersection of a minLarge tile with the band is represented.
  const padding = minLarge + 1;
  const xs = [...new Set([0, width, ...obstacles.flatMap(([x,,w]) => [x, x+w])])].sort((a,b)=>a-b);
  const ys = [...new Set([-padding,0,height,height+padding,...obstacles.flatMap(([,y,,h]) => [y,y+h])])].sort((a,b)=>a-b);
  const cols=xs.length-1, rows=ys.length-1, stride=cols+1;
  const blocked=Array.from({length:rows},()=>new Uint8Array(cols));
  for (const [x,y,w,h] of obstacles) {
    const start=xs.indexOf(x), end=xs.indexOf(x+w);
    for (let j=ys.indexOf(y); j<ys.indexOf(y+h); j++) blocked[j].fill(1,start,end);
  }
  const accessible = new Int32Array((rows+1)*stride);
  for (let bottom=0;bottom<rows;bottom++) {
    const occupied=new Uint8Array(cols);
    for (let top=bottom;top<rows;top++) {
      const h=ys[top+1]-ys[bottom];
      for(let i=0;i<cols;i++) occupied[i]|=blocked[top][i];
      if(h<minLarge) continue;
      for(let i=0;i<cols;){
        if(occupied[i]){i++;continue;}
        const left=i++;
        while(i<cols&&!occupied[i])i++;
        const w=xs[i]-xs[left];
        if(w<minLarge||Math.max(w,h)<minLarge+1)continue;
        accessible[bottom*stride+left]++;
        accessible[bottom*stride+i]--;
        accessible[(top+1)*stride+left]--;
        accessible[(top+1)*stride+i]++;
      }
    }
  }
  let mandatory=0;
  for(let j=0;j<rows;j++)for(let i=0;i<cols;i++){
    const k=j*stride+i;
    accessible[k]+=(i?accessible[k-1]:0)+(j?accessible[k-stride]:0)-(i&&j?accessible[k-stride-1]:0);
    if(!blocked[j][i]&&!accessible[k]&&ys[j]>=0&&ys[j+1]<=height)mandatory+=(xs[i+1]-xs[i])*(ys[j+1]-ys[j]);
  }
  return mandatory;
}

let cases = 0;
let empty = 0;
let cuts = 0;
let local = 0;
let nodes = 0;
for (let i = 0; i < distinct.length; i++) {
  for (let j = 0; j < i; j++) {
    for (let k = 0; k < j; k++) {
      const release = [distinct[k], distinct[j], distinct[i]];
      const id = release.join();
      const unlocked = new Set([...repeated, ...release]);
      const pool = [...unlocked, ...missing].sort((a,b) => a-b);
      const boxes = sealedBoxes(unlocked);
      const available = remainingPools(boxes, pool);
      cases++;
      if (!available.length) {
        assert(!capacities.has(id) && !chambers.has(id));
        empty++;
        continue;
      }
      assert(capacities.has(id) !== chambers.has(id));
      const byPool = capacities.get(id) ?? chambers.get(id);
      assert.equal(byPool.length, available.length);
      const obstacles = bands.map((board, i) =>
        board.filter(t => !unlocked.has(t[0])).map(t => t.slice(1))
          .concat(boxes.filter(b => b.band === i).map(b => b.rect)));
      for (const labels of available) {
        if (capacities.has(id)) {
          const cut = byPool.find(([p]) => p.join() === labels.join());
          assert(cut);
          const [, smallestLarge, expectedArea, expectedCapacity] = cut;
          assert(labels.includes(smallestLarge));
          const eligible = labels.filter(k => k < smallestLarge);
          const supply = eligible.reduce((s, k) => s + k * (k + 1), 0);
          const demand = obstacles.reduce((sum, obs, band) =>
            sum + mandatorySmallArea(width, heights[band], obs, smallestLarge), 0);
          assert.equal(demand, expectedArea);
          assert.equal(supply, expectedCapacity);
          assert(demand > supply);
          cuts++;
        } else {
          const proof = byPool.find(c => c.pool.join() === labels.join());
          assert(proof);
          const band = proof.band;
          const region = chamber(width, heights[band], obstacles[band], proof.box);
          const count = checkNoCover(region, labels);
          assert.equal(count, proof.rightNodes);
          nodes += count;
          local++;
        }
      }
    }
  }
}
assert.equal(cases, empty + capacities.size + chambers.size);
process.stdout.write(JSON.stringify({cases, empty, capacityCases: capacities.size, cuts,
  chamberCases: chambers.size, local, nodes}) + "\n");
