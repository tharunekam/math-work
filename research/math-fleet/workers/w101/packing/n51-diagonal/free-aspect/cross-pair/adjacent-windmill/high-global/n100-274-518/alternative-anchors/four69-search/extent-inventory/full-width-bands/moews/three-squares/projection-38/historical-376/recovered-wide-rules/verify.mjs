import {readFileSync} from 'node:fs';
import {prepareReplay,verifySlabs} from './geometry.mjs';
const json=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const index=json('index.json'),sources=json('source-templates.json'),compiled=new Map(),unique=new Set();
let area=0,slabs=0;for(const {name,count}of index.files){const {rows}=json(name);if(rows.length!==count)throw Error("row count");
 for(const[p,h,i,l,r,t]of rows){if(!compiled.has(i))compiled.set(i,prepareReplay(...sources[i]));
  const [W,H,tiles]=compiled.get(i)(l,r,t),key=p+":"+h;
  if(W!==p||H!==p+1||unique.has(key))throw Error("frame or duplicate");unique.add(key);
  slabs+=verifySlabs(W,H,tiles,h);area+=W*H;
 }}
const y=index.independentReconstruction;if(unique.size!==y.reconstructed||area!==y.physicalArea||slabs!==y.checkedVerticalSlabs)throw Error("summary");
console.log({rules:unique.size,area,slabs});