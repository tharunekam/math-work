import fs from "node:fs";
import {completeFrame} from "../../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/moews/three-squares/projection-38/first-anchor-cp/first44/perimeters/complete-frame.mjs";
import {forcedSpanChoices} from "../../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/moews/three-squares/projection-38/first-anchor-cp/first44/perimeters/free-span-support.mjs";

function wallPatterns(donors, side, {normalRadius, tangentRadius, scoreLimit, excluded = []}) {
  const rows = new Map(), excludedLabels = new Set(excluded);
  for (const [donorId, donor] of donors.entries()) {
    const width = Math.max(...donor.map(t => t[1] + t[3]));
    const height = Math.max(...donor.map(t => t[2] + t[4]));
    for (let symmetry = 0; symmetry < 8; symmetry++) {
      const transpose = Boolean(symmetry & 4);
      const frameW = transpose ? height : width, frameH = transpose ? width : height;
      const candidates = [];
      for (const [k, ox, oy, ow, oh] of donor) {
        if (excludedLabels.has(k)) continue;
        let [x, y, w, h] = transpose ? [oy, ox, oh, ow] : [ox, oy, ow, oh];
        if (symmetry & 1) x = frameW - x - w;
        if (symmetry & 2) y = frameH - y - h;
        if (y > normalRadius) continue;
        if (frameW !== side && frameW !== w) x = Math.round(x * (side - w) / (frameW - w));
        for (let turn = 0; turn < 2; turn++) {
          const tangent = k + turn;
          candidates.push({code: 2*k + turn, tangent, x, cost: y + 2*Number(tangent !== w), bit: 1n << BigInt(k)});
        }
      }
      const codes = [];
      function fill(start, total, used) {
        if (start === side) {
          const key = codes.join(",");
          if (!rows.has(key) || total < rows.get(key).cost) {
            rows.set(key, {codes: [...codes], cost: total, donorId, symmetry});
          }
          return;
        }
        for (const t of candidates) {
          const dx = Math.abs(start - t.x), next = total + dx + t.cost;
          if ((used & t.bit) || start + t.tangent > side || dx > tangentRadius || next > scoreLimit) continue;
          codes.push(t.code);
          fill(start + t.tangent, next, used | t.bit);
          codes.pop();
        }
      }
      fill(0, 0, 0n);
    }
  }
  return [...rows.values()].sort((a,b) => a.cost-b.cost || a.codes.length-b.codes.length);
}

function visitPerimeters(patterns, side, totalCost, visitor) {
  const byStart = new Map(), byEnds = new Map();
  const cache = Array.from({length:4}, () => new Map());
  function add(map, key, index) {
    if (!map.has(key)) map.set(key, []);
    map.get(key).push(index);
  }
  for (const [i,p] of patterns.entries()) {
    add(byStart,p.codes[0],i);
    add(byEnds,p.codes[0]+","+p.codes.at(-1),i);
  }
  function wall(i, direction) {
    const memory = cache[direction];
    if (memory.has(i)) return memory.get(i);
    const result = [];
    let start = 0;
    for (const code of patterns[i].codes) {
      const k = code>>1, w = k+(code&1), h = 2*k+1-w;
      if (direction === 0) result.push([k,start,0,w,h]);
      if (direction === 1) result.push([k,side-h,start,h,w]);
      if (direction === 2) result.push([k,start,side-h,w,h]);
      if (direction === 3) result.push([k,0,start,h,w]);
      start += w;
    }
    if (start !== side) throw Error("incorrect wall length");
    memory.set(i,result);
    return result;
  }
  function combine(left, right) {
    const result = left.slice();
    for (const t of right) {
      const prev = result.find(u => u[0] === t[0]);
      if (prev) {
        if (prev.slice(1).some((v,j) => v !== t[j+1])) return null;
      } else {
        if (result.some(u => u[1]<t[1]+t[3] && t[1]<u[1]+u[3] && u[2]<t[2]+t[4] && t[2]<u[2]+u[4])) return null;
        result.push(t);
      }
    }
    return result;
  }
  let triples = 0, matched = 0, physical = 0;
  for (const [bottom, b] of patterns.entries()) {
    if (b.cost > totalCost) break;
    const corner = b.codes[0]>>1;
    // Pick the symmetry sending the least corner label to bottom left and its longer edge horizontal.
    if (!(b.codes[0]&1) || corner >= (b.codes.at(-1)>>1)) continue;
    for (const left of byStart.get(b.codes[0]^1) ?? []) {
      const l = patterns[left], price = b.cost+l.cost;
      if (price > totalCost) break;
      if (corner >= (l.codes.at(-1)>>1)) continue;
      const bl = combine(wall(bottom,0),wall(left,3));
      if (!bl) continue;
      for (const right of byStart.get(b.codes.at(-1)^1) ?? []) {
        const r = patterns[right], subtotal = price+r.cost;
        if (subtotal > totalCost) break;
        if (corner >= (r.codes.at(-1)>>1)) continue;
        const blr = combine(bl,wall(right,1));
        if (!blr) continue;
        triples++;
        const ends = (l.codes.at(-1)^1)+","+(r.codes.at(-1)^1);
        for (const top of byEnds.get(ends) ?? []) {
          const total = subtotal+patterns[top].cost;
          if (total > totalCost) break;
          matched++;
          const tiles = combine(blr,wall(top,2));
          if (!tiles) continue;
          physical++;
          if (visitor({tiles,total,indices:[bottom,right,top,left]})) return {triples,matched,physical,stopped:true};
        }
      }
    }
  }
  return {triples,matched,physical,stopped:false};
}

function checkFrames(donors,side,labels,options,completeFrame,forcedSpanChoices){
  const patterns=wallPatterns(donors,side,options);
  const receipt={patterns:patterns.length,options,nodes:0,largestTree:0,capped:[],answer:null,histogram:{}};
  const total=visitPerimeters(patterns,side,options.totalCost,frame=>{
    const r=completeFrame(side,labels,frame.tiles,options.nodesPerFrame,[],forcedSpanChoices);
    receipt.nodes+=r.nodes;
    receipt.largestTree=Math.max(receipt.largestTree,r.nodes);
    receipt.histogram[frame.tiles.length]=(receipt.histogram[frame.tiles.length]??0)+1;
    if(r.cutoff)receipt.capped.push(frame.indices);
    if(r.answer)receipt.answer=r.answer;
    return Boolean(r.answer);
  });
  return {...receipt,...total};
}

function input(name){return JSON.parse(fs.readFileSync(new URL(name,import.meta.url),"utf8"));}
const data=input("case.json");
const control=checkFrames([data.small],58,data.small.map(t=>t[0]),{normalRadius:0,tangentRadius:0,scoreLimit:0,totalCost:0,nodesPerFrame:5000},completeFrame,forcedSpanChoices);
if(!control.answer||control.physical!==1)throw Error("58-side control failed");
const peer=input("near-134-packed.json");
const donors=[input("independent-135x136.json").rows,peer.allTilesIn135.placed,peer.exact134.placed,data.hint134];
const options={normalRadius:30,tangentRadius:35,scoreLimit:120,totalCost:Number(process.argv[2]??480),nodesPerFrame:50000,excluded:[1]};
console.log(JSON.stringify(checkFrames(donors,134,data.residual,options,completeFrame,forcedSpanChoices),null,2));
