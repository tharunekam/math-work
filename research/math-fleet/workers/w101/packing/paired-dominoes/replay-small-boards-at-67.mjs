import {readFileSync} from "node:fs";
import {oddLayouts, solveAnchoredProfile, solveOddSpecial} from "./replay-one-pair-at-51.mjs";
const lib = {oddLayouts, solveAnchoredProfile, solveOddSpecial};
const scale33 = JSON.parse(readFileSync(new URL("./scale33-native/scale-33.json", import.meta.url), "utf8"));
if (scale33.summary[0] !== 33 || scale33.partials.length || scale33.squares.length) throw Error("scale-33 result changed");
const atlas = JSON.parse(readFileSync(new URL("../n51-diagonal/consecutive-domino-prefixes-through-34.json", import.meta.url), "utf8"));
const small = atlas.stdout.split("\n").filter(line => line.startsWith("square ")).map(line => {
  const [, , side, ...tiles] = line.split(" ");
  return {side: Number(side), scales: tiles.map(row => Number(row.split(",")[0]))};
});
function forOrdinaryInventories67(side, smallSquares, visit) {
  const target = side ** 2 / 2;
  const options = Array.from({length:33}, (_,i) => i+1).filter(k => k !== 17 && 2*k <= side);
  const upper = new Array(options.length + 1).fill(0);
  for(let i=options.length-1;i>=0;i--) upper[i] = upper[i+1] + options[i] ** 2;
  const trail = [];
  function search(i, remaining) {
    if (!remaining) {
      if (trail.length>10 || trail.includes(33) || smallSquares.some(a => a.side === side && a.scales.length === trail.length && a.scales.every(k => trail.includes(k)))) visit(trail);
      return;
    }
    if (i === options.length || upper[i] < remaining || options[i]**2 > remaining) return;
    search(i+1,remaining);
    trail.push(options[i]);
    search(i+1,remaining-options[i]**2);
    trail.pop();
  }
  search(0,target);
}

function boundedExceptional67(side, maxCount, visit) {
  const ks = Array.from({length:33}, (_,i)=>i+1).filter(k=>k!==17 && 2*k<=side);
  const target = (side*side-1717)/2, mid = Math.floor(ks.length/2);
  function half(chunk, use) {
    const size=2**chunk.length, sums=new Int32Array(size), counts=new Uint8Array(size);
    for(let mask=0;mask<size;mask++) {
      if(mask){const bit=mask&-mask, i=31-Math.clz32(bit); sums[mask]=sums[mask^bit]+chunk[i]**2; counts[mask]=counts[mask^bit]+1}
      if(sums[mask]<=target&&counts[mask]<=maxCount) use(sums[mask],counts[mask],mask);
    }
  }
  const lower=ks.slice(0,mid),upper=ks.slice(mid),buckets=new Map();
  half(upper,(sum,count,mask)=>{if(!buckets.has(sum))buckets.set(sum,[]);buckets.get(sum).push([mask,count])});
  let index=0;half(lower,(sum,count,mask)=>{
    for(const [top,n] of buckets.get(target-sum)??[])if(count+n<=maxCount){
      const chosen=[];for(let i=0;i<lower.length;i++)if(mask&(1<<i))chosen.push(lower[i]);
      for(let i=0;i<upper.length;i++)if(top&(1<<i))chosen.push(upper[i]);
      visit(chosen,index++);
    }
  });
  return index;
}

function siftExceptional(lib, ks, side, steps) {
  const set = new Set(ks);
  const counts = {raw:0, norm:0};
  for (const [method,budget] of steps) {
    if (method === "raw") {
      const r = lib.solveOddSpecial(ks,17,2*side,side,budget);
      counts.raw += r.nodes;
      if (r.solution) return {kind:"positive",placement:r.solution,counts};
      if (!r.capped) return {kind:"excluded",at:method+budget,counts};
    } else {
      for (const form of [0,1]) {
        const t=lib.oddLayouts(17,form);
        const parts = t.cells.filter(([tag])=>set.has(-tag)).concat(t.special);
        parts.sort((a,b)=>b[1]*b[2]-a[1]*a[2]||a[0]-b[0]);
        const r=lib.solveAnchoredProfile(parts,side,{budget,cache:Math.min(budget,65000)});
        counts.norm += r.nodes;
        if (!r.capped&&!r.solution) return {kind:"excluded",at:method+budget,counts};
      }
    }
  }
  return {kind:"open",counts};
}

function fixedBoard67(side,ordinaryPeerSide,assigned,cb) {
const options=Array.from({length:33},(_,i)=>i+1).filter(k=>k!==17&&!assigned.includes(k));
const target=(side*side-1717)/2, suffix=new Int32Array(options.length+1);
for(let i=options.length-1;i>=0;i--)suffix[i]=suffix[i+1]+(2*options[i]<=side?options[i]**2:0);
const trail=[];let count=0,priced=0;
function validSignedBalance(ks){let s=0,reachable=1n;for(const k of ks)if(k%2){s+=k;reachable|=reachable<<BigInt(k)}return s%2===0&&Boolean(reachable&(1n<<BigInt(s/2)))}
function walk(i,remaining){if(!remaining){const chosen=new Set(trail),peer=options.filter(k=>!chosen.has(k));
 if(peer.length<11||peer.some(k=>2*k>ordinaryPeerSide))return;
 count++;if(!validSignedBalance(peer))return;priced++;if(cb)cb(trail,peer);return}
 if(i===options.length||suffix[i]<remaining||options[i]**2>remaining||trail.length===options.length-11)return;
 walk(i+1,remaining);const k=options[i];if(2*k<=side){trail.push(k);walk(i+1,remaining-k*k);trail.pop()}}
walk(0,target);return {count,balanced:priced}
}


const boards = [];
for (const side of [36,42,50]) {
  const row = {side, tested:0, nodes:0, positive:[], open:[]};
  forOrdinaryInventories67(side, small, ks => {
    row.tested++;
    const parts = ks.map(k => [-k,k,2*k]).reverse();
    for (const budget of [3000,50000,750000]) {
      const result = solveAnchoredProfile(parts,side,{budget,cache:Math.min(budget,90000)});
      row.nodes += result.nodes;
      if (result.solution) { row.positive.push({ks:[...ks],tiles:result.solution}); return; }
      if (!result.capped) return;
    }
    row.open.push([...ks]);
  });
  boards.push(row);
}
if (boards.some(row => row.open.length) || boards[0].positive.length !== 1 || boards.slice(1).some(row=>row.positive.length)) {
  throw Error("Unexpected small ordinary-board classification");
}
const placed = boards[0].positive[0];
const cells = new Uint8Array(36*36);
for (const [tag,x,y,w,h] of placed.tiles) {
  if (!placed.ks.includes(-tag) || Math.min(w,h) !== -tag || Math.max(w,h) !== -2*tag ||
      x<0 || y<0 || x+w>36 || y+h>36) throw Error("Invalid side-36 placement");
  for (let j=y;j<y+h;j++) for(let i=x;i<x+w;i++) if(cells[36*j+i]++) throw Error("Overlap");
}
if (!cells.every(v=>v===1)) throw Error("Side-36 placement has a hole");
const at57 = {tested:0, nodes:{raw:0,norm:0}, methods:{}, open:[]};
boundedExceptional67(57,10,ks=>{
  at57.tested++;
  const r = siftExceptional(lib,ks,57,[["raw",3000],["norm",10000],["raw",120000],["norm",200000]]);
  at57.nodes.raw += r.counts.raw; at57.nodes.norm += r.counts.norm;
  if(r.kind === "excluded") at57.methods[r.at] = (at57.methods[r.at] ?? 0) + 1;
  else at57.open.push([...ks]);
});
const at95 = {nodes:{raw:0,norm:0,peer:0}, methods:{}, open:[]};
at95.pool = fixedBoard67(95,126,placed.ks,(ks,peer)=>{
  const r = siftExceptional(lib,ks,95,[["raw",2500],["norm",7000]]);
  at95.nodes.raw += r.counts.raw; at95.nodes.norm += r.counts.norm;
  if (r.kind === "excluded") { at95.methods[r.at] = (at95.methods[r.at] ?? 0) + 1; return; }
  const parts = peer.map(k => [-k,k,2*k]).reverse();
  const other = solveAnchoredProfile(parts,126,{budget:5000,cache:5000});
  at95.nodes.peer += other.nodes;
  if (!other.capped && !other.solution) { at95.methods.peer5000 = (at95.methods.peer5000 ?? 0) + 1; return; }
  at95.open.push([...ks]);
});
if (at57.open.length || at95.open.length) throw Error("Open geometry inventory");
console.log(JSON.stringify({boards,at57,at95},null,2));
