import assert from "node:assert/strict";
import {solveBoundaryPair} from "./boundary-pair.mjs";

function patterns(width,height,labels){let groups=[],g=[];function gen(i,l){if(!l){groups.push(g.slice());return}if(i>=labels.length)return;gen(i+1,l);for(let k=0;k<2;k++){if(labels[i]+k>width||labels[i]+1-k>l)continue;g.push(2*i+k);gen(i+1,l-labels[i]-1+k);g.pop()}}gen(0,height);return groups}

function ground(input,left,right){const {width,height,labels}=input,grid=new Int8Array(width*height),used=new Set;const L=new Set(left),R=new Set(right);function search(){let pos=grid.indexOf(0);if(pos<0)return used.size===labels.length;const x=pos%width,y=Math.floor(pos/width);for(let i=0;i<labels.length;i++){if(used.has(i))continue;for(let t=0;t<2;t++){const c=2*i+t,dx=labels[i]+t,dy=labels[i]+1-t;if(x+dx>width||y+dy>height||(L.has(c)!==(x===0))||(R.has(c)!==(x+dx===width))||((L.has(c^1)||R.has(c^1))))continue;let cells=[];for(let j=y;j<y+dy;j++)for(let k=x;k<x+dx;k++)cells.push(j*width+k);if(cells.some(j=>grid[j]))continue;cells.forEach(j=>grid[j]=1);used.add(i);if(search())return true;cells.forEach(j=>grid[j]=0);used.delete(i)}}return false}return search()}

const stats = {total:0,positive:0,excluded:0,incompatible:0};
for (let mask=1; mask<32; mask++) {
  const labels=[1,2,3,4,5].filter(k => mask & (1 << (k-1)));
  if (labels.length > 3) continue;
  const area=labels.reduce((sum,k) => sum+k*(k+1),0);
  for (let width=1; width<=area; width++) {
    if (area % width) continue;
    const height=area/width, input={width,height,labels};
    const boundaries=patterns(width,height,labels);
    for (const left of boundaries) for (const right of boundaries) {
      const result=solveBoundaryPair(input,left,right,10000);
      const exact=ground(input,left,right);
      assert.notEqual(result.status,"deferred");
      assert.equal(result.status==="realized",exact);
      stats.total++;
      if (exact) stats.positive++;
      else stats[result.status]++;
    }
  }
}
assert.deepEqual(stats,{total:160,positive:34,excluded:14,incompatible:112});
console.log(stats);
