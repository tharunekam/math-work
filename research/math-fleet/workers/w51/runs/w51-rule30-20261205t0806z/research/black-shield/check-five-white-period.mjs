import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {symbolicStrip} from './binary-strip.mjs';
import {screen} from './five-suffix-screen.mjs';
import {follow,repeatRange} from './five-cycle-range.mjs';
import {cyclicGraph} from './cyclic-strip-classes.mjs';
import {warmedStrip} from './warmed-strip.mjs';
const read=async name=>JSON.parse(await readFile(new URL(name,import.meta.url),'utf8'));
export async function checkPeriod(period) {
  const expected=await read(`five-white-period-${period}.json`);
  const thresholds=await read('minimal-gap-thresholds.json');
  let open=thresholds.four.flatMap(([,a,b,c,d])=>
    Array.from({length:d},(_,j)=>[j,a,b,c]));
  assert.equal(open.length,expected.suffixes);
  const makeHot=width=>warmedStrip(width,follow);
  for(const stage of expected.stages) {
    const next=screen(stage.width,open,period-1,stage.width<26?symbolicStrip:makeHot);
    assert.deepEqual(next.stats,stage);
    open=next.unresolved.map(word=>word.slice(1));
  }
  const width=expected.stages.at(-1).width;
  const cycles=repeatRange(width,open,period-1,period-1,5,makeHot(width));
  assert.deepEqual(cycles,expected.cycles);
  let remaining=cycles.filter(q=>q.value<0);
  for(const stage of expected.graphs) {
    const graphs=remaining.map(q=>cyclicGraph(stage.width,q.gaps,makeHot(stage.width)));
    assert.deepEqual(graphs,stage.results);
    for(const g of graphs)assert.equal(g.internal+g.crossing,2*g.vertices);
    remaining=graphs.filter(g=>g.ambiguous);
  }
  assert.equal(remaining.length,0);
  console.log(JSON.stringify({period,suffixes:expected.suffixes,
    graphs:expected.graphs.map(g=>g.results.length),remaining:remaining.length}));
}
