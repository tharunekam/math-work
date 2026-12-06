import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span} from '../five-mark-1-2-53/split-descent.mjs';
import {allCharts} from '../sadowski-rank-five/positive-charts.mjs';
import {makeCurve,heights,constants,minimumHeight,arithmeticBounds,saturate,isogenyChecks,enumerate} from './arithmetic.mjs';

const data=JSON.parse(readFileSync(new URL('classifications.json',import.meta.url),'utf8'));
for(const row of data) {
  const cfg=row.configuration, {roots,gs}=makeCurve(cfg);
  for(const [x,y,z] of gs)assert.equal(y*y,roots.reduce((v,e)=>v*(x-e*z*z),1n));
  const upper=selmer(cfg);assert.equal(upper.rankBound,3);assert.deepEqual(upper,row.descent);
  const generators=[...roots.map(e=>[e,0n,1n]),...gs], labels=[-1n,...cfg.primes.map(BigInt)];
  assert.equal(span(generators.map(([x,y,z])=>globalClass(x,z,roots,labels))).size,32);
  const box=heights(cfg).box;assert.deepEqual(box,row.gram);
  const bounds=constants(box);assert.deepEqual(bounds,row.constants);
  assert.deepEqual(minimumHeight(cfg),row.min);
  const {Cminus,Cplus}=arithmeticBounds(cfg);assert.deepEqual([Number(Cminus),Number(Cplus)],row.dup);
  // pi>3.14, covolume^2 <= upperDet/scale^3, minimum hhat > 1/4.
  const cut=BigInt(row.indexUpper),scale=BigInt(bounds.scale);
  assert.ok(4800n**2n*BigInt(bounds.upperDet)<314n**2n*cut**2n*scale**3n);
  const reductions=saturate(cfg,row.indexUpper-1,9900);
  for(const rows of Object.values(reductions))assert.equal(rows.length,3);
  assert.deepEqual(reductions,row.saturation);
  assert.deepEqual(isogenyChecks(cfg),row.isogeny);
  const cap=cfg.p===14904?10:12;
  const scan=enumerate(cfg,cap);assert.deepEqual(scan,row.search);
  assert.equal(scan.evaluated,((2*cap+1)**3-1)/2);
  const charts=allCharts(scan);assert.deepEqual(charts,row.charts);
  console.log(JSON.stringify({coefficients:cfg.abc,rank:3,words:scan.evaluated,factors:charts.divs,solutions:charts.rows}));
}
