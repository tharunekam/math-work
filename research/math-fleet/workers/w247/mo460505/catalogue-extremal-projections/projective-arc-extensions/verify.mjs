import assert from 'node:assert/strict';
import {C, ids, generators, read, exteriorDesign, chart66, chartTemplate, templateGroup, symMutation, orthogonal, fastCharts} from './charts.mjs';
const receipt=[];
for(let i=0;i<3;i++){
 const d=exteriorDesign(C[i],ids),h=chart66(d),t=chartTemplate(d,h),G=templateGroup(d,t,h,generators[i]);
 const baseline=orthogonal(h);assert.equal(baseline.sols.length,1);
 const n=7,changes=symMutation(t,G,n);assert.equal(changes.truncated,0);
 const cache=new Map,all=new Set;let possible=0;
 for(const col of changes.representatives){
  const v=fastCharts(t,col,cache);possible+=v.solutions.length;
  for(const g of G){const a=Array(130);for(let e=0;e<130;e++)a[g.E[e]]=col[e]<0?-1:g.P[col[e]];all.add(a.join(','));}
 }
 assert.equal(possible,0);receipt.push({catalogue:i+1,perDirectionColourings:h.counts.map(v=>v.normalized),originalCompleteChoices:baseline.sols.length,compatibilityPairCountHistogram:baseline.edgeCompatibilityHistogram,originalGlobalSearchNodes:baseline.nodes,sevenChangedClassRepresentatives:changes.representatives.length,sevenChangedClassLabelled:all.size,otherCompleteChoices:possible});
}
assert.deepEqual(receipt,JSON.parse(read('receipt.json')));console.log(JSON.stringify(receipt));
