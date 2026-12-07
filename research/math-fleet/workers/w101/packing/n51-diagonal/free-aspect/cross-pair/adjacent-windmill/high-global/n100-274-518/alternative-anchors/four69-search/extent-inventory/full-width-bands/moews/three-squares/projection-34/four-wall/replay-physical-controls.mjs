import { readFile } from 'node:fs/promises';
import { projectionEngine, realizeProjection } from './cross-wall-projection.mjs';
import { checkCross, crossWalls } from './perpendicular-inventories.mjs';
import { physicalSweep, sweepControls } from './full-physical-sweep.mjs';
const control=JSON.parse(await readFile(new URL('./physical-positive-controls.json',import.meta.url),'utf8'));
for (const board of control.boards){const side=Math.max(...board.map(row=>row[1]+row[3])),grid=new Uint8Array(side*side),seen=new Set();
 for(const [k,x,y,w,h] of board){if(seen.has(k)||Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>side||y+h>side)throw Error('dimensions or duplicate');seen.add(k);
 for(let a=x;a<x+w;a++)for(let b=y;b<y+h;b++)if(grid[a+side*b]++)throw Error('overlap');}
 if(grid.some(c=>c!==1))throw Error('uncovered cell');}
const cross=checkCross(control.boards,{projectionEngine,realizeProjection},crossWalls);
if(JSON.stringify(cross)!==JSON.stringify(control.crossControl))throw Error('perpendicular replay');
const geometry=sweepControls(control.boards,physicalSweep);
if(JSON.stringify(geometry)!==JSON.stringify(control.physical))throw Error('physical 2D replay');
console.log('Five original square layouts, both transverse projections and four unhinted Recamán reconstructions passed.');
