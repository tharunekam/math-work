import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {physicalAdj, exactPhysical, vHull, witnessData} from './verify-pole-physical-skeleton.mjs';
import {poleOrderList, physicalOrder, rankMod} from './verify-pole-extreme-fibers.mjs';
const dir=path.dirname(fileURLToPath(import.meta.url));
const read=name=>JSON.parse(fs.readFileSync(path.join(dir,name),'utf8'));
function adaptiveCatalog(adj,ord){const opts=[],masks=[0,1,2,4,8,16,32,64,128,7,56,192,85,170,3,6,24,48,96,129,17,34,68,136,9,18,36,72,144,33,66,132];for(let d=0;d<2;d++){opts.push({side:d,mask:0,n:0,den:1});for(const m of masks.slice(1))for(const k of [[1,10],[1,3],[1,1]])opts.push({side:d,mask:m,n:k[0],den:k[1]});}return opts;}
function rayChoices(w,adj,ord,opts){const W=w.reduce((s,x)=>s+x,0),all=[],pool=new Map(),base=[],I=[27136,38144],ext=I.map(S=>w.slice(0,8).map((_,i)=>w.reduce((s,x,j)=>s+((S>>j&1)&&(adj[i]>>j&1)?2*x:0),0))),r=W;
function data(z,d){const key=d+';'+z.join();if(pool.has(key))return pool.get(key);let a=z.map((_,i)=>z.reduce((s,x,j)=>s+((adj[i]>>j&1)?x:0),0)+ext[d][i]),cost=z.reduce((s,x,i)=>s+x*(a[i]+ext[d][i]),0)/2;const q={z,a,cost,d,ext:ext[d],id:all.length};all.push(q);pool.set(key,q);return q;}
for(let k=0;k<2*ord.length;k++){const d=k%2;base.push(data(physicalOrder(w,I[d],ord[k>>1]).slice(0,8),d));}
const best=witnessData(w,adj),d=+(best.arg[0]===I[1]);const direct=data(best.z.slice(0,8),d);const slots=[direct,...base];
for(const d of [0,1]){const A=w.reduce((s,x,j)=>s+(I[d]>>j&1?x:0),0),R=W-2*A,cap=w.slice(0,8).map(x=>2*x),live=cap.reduce((s,x,i)=>s|((x>0)<<i),0);
for(let s=0;s<256;s++)if(!(s&~live)){let z=cap.map((x,i)=>s>>i&1?x:0),rem=R-z.reduce((a,b)=>a+b,0);if(rem<0)continue;if(rem===0){data(z,d);continue;}for(let j=0;j<8;j++)if(!(s>>j&1)&&rem<=cap[j]){let v=z.slice();v[j]=rem;data(v,d);}}}
for(const cfg of opts){let best=null,score=Infinity;for(const e of all)if(e.d===cfg.side){let m=0;for(let i=0;i<8;i++)if(cfg.mask>>i&1)m+=e.z[i];let v=cfg.den*e.cost-cfg.n*W*m;if(v<score){score=v;best=e;}}slots.push(best);}return {W,w,slots,ext};}

const retainedTables = new WeakMap();
function physicalTable(w, graph, orders, options) {
  let out=retainedTables.get(w);
  if(out)return out;
  const data=rayChoices(w,graph,orders,options);
  const bytes=new Uint16Array(16*data.slots.length);
  for(const [k,slot] of data.slots.entries()){
    const exterior=slot.d ? 38144 : 27136;
    for(let j=0;j<16;j++){
      const v=j<8?slot.z[j]:(exterior>>j&1?2*w[j]:0);
      if(!Number.isSafeInteger(v)||v<0||v>=65536)throw Error('selector representation');
      bytes[16*k+j]=v;
    }
  }
  out={W:data.W,bytes};
  retainedTables.set(w,out);
  return out;
}
function verifyPhysicalCell(vertices, ids, controls, graph, orders, options) {
  const tables = controls.length;
  const dim = 16 * tables;
  const count = ids.length;
  const mass = new Int32Array(count);
  const selectors = new Int32Array(count * dim);
  const adjacencyPrices = new Int32Array(count * dim);
  const total = controls.reduce((s, entry) => s + entry[1], 0);
  if (!controls.every(([k,t]) => Number.isSafeInteger(k) && k >= 0 && Number.isSafeInteger(t) && t > 0)) throw Error('invalid assignment weights');
  for (let i = 0; i < count; i++) {
    const w = vertices[ids[i]], data = physicalTable(w, graph, orders, options);
    mass[i] = data.W;
    if (total * data.W * data.W * 100 >= Number.MAX_SAFE_INTEGER) throw Error('integer bound');
    for (let h = 0; h < tables; h++) {
      const [key, multiplicity] = controls[h];
      if(16*(key+1)>data.bytes.length)throw Error('unknown assignment');
      const z=data.bytes.subarray(16*key,16*(key+1));
      if (z.some((v,j) => v < 0 || v > 2*w[j]) || z.reduce((a,b) => a+b,0) !== mass[i]) throw Error('physical half');
      const base = i * dim + h * 16;
      for (let j = 0; j < 16; j++) {
        selectors[base+j] = z[j];
        const price = multiplicity * z.reduce((s,v,k) => s + (graph[j] >> k & 1 ? v : 0),0);
        if (price >= 2**31) throw Error('integer range');
        adjacencyPrices[base+j] = price;
      }
    }
  }
  for (let i = 0; i < count; i++) {
    for (let j = 0; j <= i; j++) {
      let cross = 0;
      const a = i * dim, b = j * dim;
      for (let t = 0; t < dim; t++) cross += selectors[a+t] * adjacencyPrices[b+t];
      if (25*cross > 4*mass[i]*mass[j]*total) throw Error('negative polarized energy '+ids[i]+','+ids[j]);
    }
  }
  return {rays:count, polarized_checks:count*(count+1)/2, tables};
}
function run(data, input) {
  const rows = exactPhysical(0,input);
  const all = Array.from({length:16},(_,i) => Array.from({length:16},(_,j) => +(i === j))).concat(rows);
  const vertices = vHull(rows,{cap:60000}).V, graph=physicalAdj(), orders=poleOrderList(graph), options=adaptiveCatalog(graph,orders);
  if (vertices.length !== 5237 || vertices[data.apex].join() !== data.apex_weights.join()) throw Error('apex identity');
  const result=[];
  for (const cell of data.cells) {
    const indices=vertices.map((w,i) => cell.faces.every(j=>all[j].reduce((s,v,h)=>s+v*w[h],0)===0)?i:-1).filter(i=>i>=0);
    for (const i of cell.apices) if (!indices.includes(i)) indices.push(i);
    if (rankMod(indices.map(i=>vertices[i]))!==16) throw Error('full dimension');
    result.push({face_path:cell.faces,apices:cell.apices,...verifyPhysicalCell(vertices,indices,cell.controls,graph,orders,options)});
  }
  return {region:296, dimension:15, checked_cells:result.length, polarized_checks:result.reduce((s,c)=>s+c.polarized_checks,0), cells:result};
}

export {adaptiveCatalog,physicalTable};
if(path.resolve(process.argv[1]??'')===fileURLToPath(import.meta.url)){
  console.log(JSON.stringify(run(read('pole-296-pyramid-certificates.json'),read('pole-physical-skeleton-input.json').find(v=>v.u===0)),null,2));
}
