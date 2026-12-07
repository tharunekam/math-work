import assert from 'node:assert/strict';
import {blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {sharpData} from './audit-sharp-prices.mjs';
const popcount=n=>n.toString(2).replace(/0/g,'').length;
const dot=(x,y)=>x.reduce((s,w,k)=>s+w*y[k],0);

export function menu(I,corners){
  const pairs=corners.map(c=>{
    const options=c.options.flatMap((y,j)=>y.every((v,k)=>!((I&c.mask)>>k&1)||v===2)?[j]:[]);
    assert.equal(options.length,2);
    return options;
  });
  const links=corners.map(()=>[]);
  const mixed=(i,j,a,b)=>dot(corners[i].adjOptions[a],corners[j].options[b]);
  for(let i=0;i<corners.length;i++)for(let j=0;j<i;j++){
    const costs=[0,1].map(f=>mixed(i,j,pairs[i][0],pairs[j][f])+mixed(i,j,pairs[i][1],pairs[j][1^f]));
    if(Math.min(...costs)>8)return {ok:false,reason:'pair',masks:[corners[i].mask,corners[j].mask],costs};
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
      if(signs[j]>=0){if(signs[j]!==s)return {ok:false,reason:'parity',masks:[corners[pending[h]].mask,corners[j].mask]};}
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
  return {ok:true,pentagons:corners.map(c=>c.mask),labels,orientation_components:ncomponents,maximum_twice_scaled_mixed_cost:maximum};
}

export function rootSharpPolicies(adjacency,poly,I,U){
  const B=blocks(poly,adjacency), n=poly.sites.length;
  if(n<5||n>16)throw Error('unsupported size');
  const rows=B.owner(I).concat(B.choices(I,1,10).map(([v,r])=>v&U?r:r.map(x=>-x)),B.fail(I,U));
  const corners=[];
  for(let mask=0;mask<(1<<n);mask++){
    if(popcount(mask)!==5||popcount(mask&I)!==2)continue;
    if(!B.nb.every((row,j)=>!(mask>>j&1)||popcount(mask&row)===2))continue;
    if(rows.some(r=>r.reduce((s,w,j)=>s+w*((mask>>j)&1),0)<0))continue;
    corners.push(sharpData(mask,B.nb));
  }
  const trace=menu(I,corners);
  if(!trace.ok)return {trace,sharpPolicies:null};
  const sharpPolicies=Object.fromEntries(corners.map((c,i)=>[c.mask,trace.labels[i].map(k=>c.options[k])]));
  return {trace,sharpPolicies};
}
