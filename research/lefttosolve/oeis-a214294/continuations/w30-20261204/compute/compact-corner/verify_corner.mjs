import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";

const [catalogPath, output] = process.argv.slice(2);
const frozen = readFileSync(catalogPath);
const hash = data => createHash("sha256").update(data).digest("hex");
if (hash(frozen) !== "cdbf623e1a51a443b6cd7748872453d7c71ce8bd5762ee70a074bbee445ca845")
  throw Error("unexpected prior catalogue bytes");
const key = cells => [...cells].sort((a,b)=>a-b).join(",");
const prior = new Set(JSON.parse(frozen).map(key));

// Reference holes are encoded at fixed stride 64. In each open window the
// board extends two cells beyond the right and bottom counting boundaries.
function makeOracle(k) {
  const w = k+2;
  const footprints = [], near = Array.from({length:w*w},()=>[]), core = [];
  for (let r=0;r<k;r++) for(let c=0;c<k;c++) core.push(r*w+c);
  for (let r=0;r<w;r++) for(let c=0;c<w;c++) {
    for (const dy of [-1,1]) for(const dx of [-1,1]) {
      const er=r+2*dy, ec=c+2*dx;
      if(er<0||er>=w||ec<0||ec>=w) continue;
      const shape=[r*w+c,(r+dy)*w+c,er*w+c,r*w+c+dx,r*w+ec];
      if(!shape.some(p=>Math.floor(p/w)<k && p%w<k)) continue;
      const id=footprints.push(shape)-1;
      for(const p of shape) near[p].push(id);
    }
  }
  const occupied=new Uint8Array(w*w), blocked=new Uint8Array(footprints.length);
  const available=Int16Array.from(near,a=>a.length);
  function mark(p,delta) {
    occupied[p]+=delta;
    for(const id of near[p]) {
      const previous=blocked[id]; blocked[id]+=delta;
      if(previous===0 || blocked[id]===0)
        for(const q of footprints[id]) available[q]-=delta;
    }
  }
  let nodes=0;
  function dfs() {
    nodes++;
    let selected=-1, n=Infinity;
    for(const p of core) if(!occupied[p] && available[p]<n) {
      selected=p; n=available[p];
      if(n===0) return false;
    }
    if(selected<0) return true;
    for(const id of near[selected]) if(!blocked[id]) {
      for(const p of footprints[id]) mark(p,1);
      const ok=dfs();
      for(const p of footprints[id]) mark(p,-1);
      if(ok) return true;
    }
    return false;
  }
  return {test(pattern) {
    const cells=pattern.map(p=>Math.floor(p/64)*w + p%64);
    for(const p of cells) mark(p,1);
    const ok=dfs();
    for(const p of cells) mark(p,-1);
    return ok;
  },nodes:()=>nodes};
}

let patterns=[[]], old=0;
const ledger=[];
for(const k of [3,5,7,9,11,13,15,17]) {
  const extension=[];
  for(let r=0;r<k;r++) for(let c=0;c<k;c++) if(r>=old || c>=old) extension.push(64*r+c);
  const oracle=makeOracle(k), accepted=[]; let tested=0;
  function extend(candidate,start) {
    tested++;
    if(oracle.test(candidate)) accepted.push([...candidate]);
    if(candidate.length===3) return;
    for(let j=start;j<extension.length;j++) {
      candidate.push(extension[j]); extend(candidate,j+1); candidate.pop();
    }
  }
  for(const before of patterns) extend([...before],0);
  ledger.push({width:k,tested,accepted:accepted.length,search_nodes:oracle.nodes()});
  patterns=accepted; old=k;
}
const actual=new Set(patterns.map(key));
if(actual.size!==662 || actual.size!==prior.size || ![...actual].every(p=>prior.has(p)))
  throw Error("independently enumerated corner patterns differ from frozen catalogue");
const table=JSON.parse(frozen).filter(p=>p.every(v=>Math.floor(v/64)<16 && v%64<16));
const pairs=table.filter(p=>p.length===2), triples=table.filter(p=>p.length===3);
if(pairs.length!==4 || triples.length!==554) throw Error("clear-cross filter mismatch");
writeFileSync(output,JSON.stringify({verified_patterns:actual.size,frozen_sha256:hash(frozen),
  layers:ledger,pairs:pairs.length,triples:triples.length},null,2)+"\n");
