import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {arithmeticBounds} from '../eleven-five-mark-classes/group.mjs';
import {allModels,factorEngine} from '../origin-catalog/origin-catalog.mjs';
import {rankEightLogarithms} from './rank-eight-logarithms.mjs';
import {searchCharts} from './chart-search.mjs';

const groups=JSON.parse(readFileSync(new URL('certificates.json',import.meta.url),'utf8'));
const packet=JSON.parse(readFileSync(new URL('all-charts.json',import.meta.url),'utf8'));
for(const row of packet.rows) {
  const base=groups.rows.find(item=>item.cfg.abc.join('/')===row.cfg.abc.join('/'));
  assert.deepEqual(row.cfg,base.cfg);
  assert.deepEqual(row.constants,base.constants);
  const plus=arithmeticBounds(row.cfg).Cplus;
  const log=rankEightLogarithms(row.cfg,row.constants,plus);
  assert.deepEqual(log,row.logarithms);
  const scan=searchCharts(row.cfg,base.gram,log,plus);
  assert.deepEqual(scan,row.scan);
  const charts=allModels(scan,factorEngine());
  assert.deepEqual(charts,row.charts);
  const original=charts.models.find(model=>model.abc.join('/')===row.cfg.abc.join('/'));
  assert.ok(original);
  for(const [x,y] of base.known) assert.ok(original.marks.some(mark=>mark[0]===x&&mark[1]===y));
  console.log(JSON.stringify({abc:row.cfg.abc,wordCap:log.coefficientBound,
    exactGroupWords:scan.exactWords,eligibleCoordinates:scan.eligible.length,
    divisors:charts.divisors,models:charts.models}));
}
