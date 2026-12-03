import fs from 'node:fs';
import crypto from 'node:crypto';
import {cover} from '../source-audit/release-0937/corner-physical.mjs';

const root='/workspace/scratch/180210011b6a/packing35/strategy';
const board=35;
const central=(x,y)=>(x>=7&&x<28&&y>=7&&y<28)||(x>=14&&x<21)||(y>=14&&y<21);
const targets=[];
for(let y=0;y<board;y++)for(let x=0;x<board;x++)if(central(x,y))targets.push([x,y]);
const before=performance.now();
const result=cover({width:35,height:35,extendRight:0,extendBottom:0,
  targets,maxHoles:0,maxNodes:50000});
const elapsed=(performance.now()-before)/1000;
let verification=null;
if(result.solution){
  const used=new Set();
  for(const [x,y,hx,hy] of result.solution.tiles){
    const cells=[[x,y],[x+hx,y],[x+2*hx,y],[x,y+hy],[x,y+2*hy]];
    if(new Set(cells.map(([a,b])=>35*b+a)).size!==5)throw Error('tile size');
    for(const [a,b] of cells){
      if(a<0||a>=35||b<0||b>=35)throw Error('outside board');
      const k=35*b+a;if(used.has(k))throw Error('overlap');used.add(k);
    }
  }
  for(const [x,y] of targets)if(!used.has(35*y+x))throw Error('missing required cell');
  verification={passed:true,tiles:result.solution.tiles.length,coveredCells:used.size,
    requiredCells:targets.length,uncoveredBoardCells:1225-used.size,
    scope:'A positive cover of a relaxation; outer optional cells need not be covered or obey corner budgets.'};
}
const input=fs.readFileSync(new URL('../source-audit/release-0937/corner-physical.mjs',import.meta.url));
const receipt={experiment:'clean-central-window-and-wide-cross',maxNodes:50000,
  elapsedSeconds:elapsed,requiredCells:targets.length,definition:'[7,28)^2 union rows14..20 union columns14..20',
  allowedHoles:0,sourceSha256:crypto.createHash('sha256').update(input).digest('hex'),
  ...result,verification,
  scope:'Finite geometric relaxation probe only; neither a whole-board packing at242tiles nor an impossibility certificate.'};
fs.writeFileSync(root+'/central-profile-probe.json',JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify({...receipt,solution:receipt.solution?{tiles:receipt.solution.tiles.length}:null},null,2));
