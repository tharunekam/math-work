import { readFileSync } from 'node:fs';
import { boundsReader } from './walk-bounds.mjs';
import { twoSidedReader } from './two-ended.mjs';
import { rootSubsetReader } from './first-edge.mjs';
const read=n=>readFileSync(new URL(n, import.meta.url),'utf8');
const base='../../unseeded-pair/memo/positive-subgraphs/';
const original=read(base+'reader.mjs'),data=read(base+'antichain/GraphMemoData.lean');
const expected=JSON.parse(read('./observations.json')).full_root_comparison;
const row=process.argv[2]??'two-ended';
const cases=row==='walk-bounds'?expected.short_backward_walk_masks.map(x=>[boundsReader(original,x.k,x.mode),x.dfs]):row==='two-ended'?expected.two_ended_simple_paths.map(x=>[twoSidedReader(original,x),x.calls]):row==='first-edge'?[[rootSubsetReader(original),expected.original_path_visits]]:[];
if(!cases.length) throw Error('choose two-ended, walk-bounds, or first-edge');
for(const [source,expectedVisits] of cases) {
  const {replaySeed}=await import('data:text/javascript;base64,'+Buffer.from(source).toString('base64'));
  const result=await replaySeed(data,[0,0],{},true);
  if(result.report.nodes!==69806||result.report.finalOffset!=='76751483715098673'||result.report.pruningCalls!==expectedVisits)throw Error('reference replay diverged');
  console.log(JSON.stringify({nodes:result.report.nodes,pathVisits:result.report.pruningCalls,cursor:result.report.finalOffset}));
}
