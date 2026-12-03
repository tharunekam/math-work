import fs from 'node:fs';
import {cover} from '../source-audit/release-0937/corner-physical.mjs';

const root='/workspace/scratch/180210011b6a/packing35/strategy';
const records=JSON.parse(fs.readFileSync(new URL('../source-audit/release-0937/global-controls.json',import.meta.url)));
const geometry=([r,c,i,j])=>[[r+i,c+j],[r,c+j],[r-i,c+j],[r+i,c],[r+i,c-j]];
const trace=([r,c,i,j])=>[c+j,r+i,-j,-i];
const traceCells=([x,y,hx,hy])=>[[y,x],[y,x+hx],[y,x+2*hx],[y+hy,x],[y+2*hy,x]];
const central=(r,c)=>(r>=7&&r<28&&c>=7&&c<28)||(r>=14&&r<21)||(c>=14&&c<21);
const mutable=(r,c)=>(r>=10&&r<25)&&(c<8||c>=27);
const base=records[0];
const fixed=base.tiles.filter(t=>!geometry(t).some(([r,c])=>mutable(r,c))).map(trace);
const occupied=new Set(fixed.flatMap(traceCells).map(([r,c])=>35*r+c));
if(occupied.size!==5*fixed.length)throw Error('invalid fixed source');
const targets=[];
for(let r=0;r<35;r++)for(let c=0;c<35;c++)if(central(r,c)&&!occupied.has(35*r+c))targets.push([c,r]);
const blockers=[...occupied].map(k=>[k%35,Math.floor(k/35)]);
const before=performance.now();
// The reusable oracle calls preblocked cells "forced holes". Here they are
// physically occupied by the retained tiles. They lie outside its required
// cells, and subtracting their count leaves precisely three real hole choices.
const raw=cover({width:35,height:35,extendRight:0,extendBottom:0,targets,
  forced:blockers,maxHoles:blockers.length+3,maxNodes:1000000,
  permittedHole:(x,y)=>x===17||y===17});
const result={experiment:'repair-two-boundary-arms-of-241-witness',
  parentSource:base.source,fixedTiles:fixed.length,remainingRequired:targets.length,
  maxNodes:1000000,elapsedSeconds:(performance.now()-before)/1000,
  status:raw.status,nodes:raw.nodes,
  scope:'Relaxation with fixed witness tiles; only central637cells are required. No global15-hole bound or corner catalogs are imposed.'};
if(raw.solution){
  const tiles=[...fixed,...raw.solution.tiles];
  const used=new Set();
  for(const tile of tiles)for(const [r,c] of traceCells(tile)){
    if(r<0||r>=35||c<0||c>=35)throw Error('outside board');
    const k=35*r+c;if(used.has(k))throw Error('overlap');used.add(k);
  }
  const holes=[];
  for(let r=0;r<35;r++)for(let c=0;c<35;c++)if(!used.has(35*r+c))holes.push([r,c]);
  const centralHoles=holes.filter(([r,c])=>central(r,c));
  if(centralHoles.length>3||centralHoles.some(([r,c])=>r!==17&&c!==17))throw Error('required coverage');
  result.solution={tiles,holes,centralHoles,verified:true};
}
fs.writeFileSync(root+'/central-repair-probe.json',JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify({...result,solution:result.solution?{tileCount:result.solution.tiles.length,
  holeCount:result.solution.holes.length,centralHoles:result.solution.centralHoles,verified:true}:null},null,2));
