import { sectorCatalog } from '../sector-tools.mjs';

// A sector enters via a vertical or horizontal interface, alternating around the board.
const shapes = [[7,7],[7,8],[8,8],[8,7]];
const widths = [7,7,8,8];
const labels = widths.map(w => new Int8Array(4**w));
const catalogs = shapes.map(([a,b]) => [0,1,2,3].map(k => sectorCatalog(a,b,k,0).fronts));
const mate = (q,w) => {
  const base = 2**w, complement = base*base-1-q;
  return (complement%base)*base + Math.floor(complement/base);
};
function eachEdge(i,k,visit) {
  for (const [h,v] of catalogs[i][k]) {
    visit(i%2 ? h : v,mate(i%2 ? v : h,widths[(i+1)%4]));
  }
}
let rounds = 0;
while (true) {
  let changed = 0;
  for (let i=0;i<4;i++) {
    const src=labels[i], dst=labels[(i+1)%4];
    const defaultFloor=src.reduce((a,b)=>Math.max(a,b),0)+7-3*4;
    for (let j=0;j<dst.length;j++) if (dst[j]<defaultFloor) {dst[j]=defaultFloor; changed++;}
    for (let k=0;k<=3;k++) eachEdge(i,k,(q,r) => {
      const needed=7+src[q]-3*k;
      if (dst[r]<needed) {dst[r]=needed; changed++;}
    });
  }
  if (!changed) break;
  if (++rounds>12) throw Error('potential relaxation did not stabilize');
}
const nodes=[], intern=new Map();
function encode(scores,width) {
  function visit(bit,mask) {
    if (bit===2*width) return scores[mask];
    const field=(bit%2)*width+Math.floor(bit/2);
    const lo=visit(bit+1,mask), hi=visit(bit+1,mask|2**field);
    if (lo===hi) return lo;
    const key=field+','+lo+','+hi;
    if (!intern.has(key)) {intern.set(key,6+nodes.length);nodes.push([field,lo,hi]);}
    return intern.get(key);
  }
  return visit(0,0);
}
const roots=labels.map((s,i)=>encode(s,widths[i]));
function read(i,mask) {
  let at=roots[i];
  for(let j=0;at>=6;j++) {
    if (j>=16) throw Error('malformed decision graph');
    const [bit,lo,hi]=nodes[at-6];
    at=(mask>>>bit)&1 ? hi : lo;
  }
  return at;
}
const counts=[];
for (let i=0;i<4;i++) {
  const levels=Array(6).fill(0), matches=[];
  for (let m=0;m<labels[i].length;m++) {
    const score=read(i,m);
    if (score!==labels[i][m] || score<0 || score>5) throw Error('bad potential');
    levels[score]++;
  }
  for (let k=0;k<=3;k++) {
    let checked=0;
    eachEdge(i,k,(q,r)=>{
      if (7+read(i,q)>3*k+read((i+1)%4,r)) throw Error('false local inequality');
      checked++;
    });
    matches.push(checked);
  }
  counts.push({dimensions:shapes[i],levels,matches});
}
console.log(JSON.stringify({rounds,widths,roots,nodes,counts}));
