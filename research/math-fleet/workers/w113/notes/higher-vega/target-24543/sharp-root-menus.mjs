import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalAdj,blocks,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {sharpData} from './audit-sharp-prices.mjs';

const seed=JSON.parse(readFileSync(new URL('price-forest.json',import.meta.url),'utf8'));
const A=physicalAdj(),P=weightPoly(A,24543),B=blocks(P,A);
const roots=verifySeedForest(seed,A).residuals;
const popcount=n=>n.toString(2).replace(/0/g,'').length;
const dot=(x,y)=>x.reduce((s,w,k)=>s+w*y[k],0);
const pentagons=[];
for(let m=0;m<(1<<P.sites.length);m++){
  if(popcount(m)!==5)continue;
  if(B.nb.every((row,j)=>!(m>>j&1)||popcount(row&m)===2))
    pentagons.push(sharpData(m,B.nb));
}
assert.equal(pentagons.length,62);

function menu(I,corners){
  const pairs=corners.map(c=>{
    const options=c.options.flatMap((y,j)=>y.every((v,k)=>!((I&c.mask)>>k&1)||v===2)?[j]:[]);
    assert.equal(options.length,2);
    return options;
  });
  const links=corners.map(()=>[]);
  const mixed=(i,j,a,b)=>dot(corners[i].adjOptions[a],corners[j].options[b]);
  for(let i=0;i<corners.length;i++)for(let j=0;j<i;j++){
    const costs=[0,1].map(f=>mixed(i,j,pairs[i][0],pairs[j][f])+mixed(i,j,pairs[i][1],pairs[j][1^f]));
    assert.ok(Math.min(...costs)<=8);
    if(Math.max(...costs)<=8)continue;
    const flip=Number(costs[0]>8);
    links[i].push([j,flip]);
    links[j].push([i,flip]);
  }
  const signs=corners.map(()=>-1);
  let ncomponents=0;
  for(let i=0;i<corners.length;i++){
    if(signs[i]>=0)continue;
    ncomponents++;
    const pending=[i];
    signs[i]=0;
    for(let h=0;h<pending.length;h++)for(const [j,flip] of links[pending[h]]){
      const s=signs[pending[h]]^flip;
      if(signs[j]>=0)assert.equal(signs[j],s);
      else{signs[j]=s;pending.push(j);}
    }
  }
  const labels=pairs.map((p,i)=>[p[signs[i]],p[1^signs[i]]]);
  let maximum=0;
  for(let i=0;i<corners.length;i++)for(let j=0;j<=i;j++){
    const q=mixed(i,j,labels[i][0],labels[j][0])+mixed(i,j,labels[i][1],labels[j][1]);
    assert.ok(q<=8);
    maximum=Math.max(maximum,q);
  }
  return {pentagons:corners.map(c=>c.mask),labels,orientation_components:ncomponents,maximum_twice_scaled_mixed_cost:maximum};
}
const certified=roots.map(({I,U},index)=>{
  const rows=B.owner(I).concat(B.choices(I,1,10).map(([v,r])=>v&U?r:r.map(x=>-x)),B.fail(I,U));
  const corners=pentagons.filter(c=>rows.every(r=>r.reduce((s,w,j)=>s+w*((c.mask>>j)&1),0)>=0));
  return {index,I,U,...menu(I,corners)};
});
assert.equal(certified.length,238);
assert.ok(certified.every(r=>r.orientation_components<=2));
console.log(JSON.stringify({support:24543,policy_weights:[1,1],roots:certified},null,2));
