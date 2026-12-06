import {readFileSync, writeFileSync} from 'node:fs';
import {join, dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {preparePairModels} from './joint-carriers.mjs';
import {signedPhysicalProjection} from '../../project-conditional-signed-sixflat-flags.mjs';
import {replayAmbientWitness} from '../../ambient-generation.mjs';
import {signedPlaneFrontier} from '../../aperiodic-signed-plane-frontier.mjs';
import {translatedFragmentScreen} from '../../../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {propagatePoint} from '../../screen-bare-p1.mjs';
import {implicationPropagation} from '../../ambient-no21/screen.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const read = path => JSON.parse(readFileSync(path));
const local = path => read(join(here, path));
const [study, baseMask, conditionalMask, templates, mode, nativeText, pairText, budgetText, priorFile, output] = process.argv.slice(2);
if (!output || !['pair', 'native'].includes(mode)) {
  throw Error('Expected study base_mask conditional_mask templates pair|native native_id pair_id|none budget prior_json|- output');
}
const limit = Number(budgetText);
if (!Number.isSafeInteger(limit) || limit <= 0 || limit > 1000000) throw Error('invalid node budget');
const g = preparePairModels(study, baseMask, conditionalMask, templates);
const n = g.na.find(r => r.id === Number(nativeText));
if (!n) throw Error('unregistered native row');
const archived = priorFile.startsWith('@') ? read(priorFile.slice(1)) : null;
const prior = priorFile === '-' || archived ? null : read(priorFile).pending;
if (prior && !prior.length) throw Error('completed predecessor');
const base = new Map(g.geometry.initial);
for (const d of [41, 1141, 1211]) base.set(d, 1170);
const h = signedPhysicalProjection({graph: {A:g.A}, original:base},
    {F:Uint8Array.from(g.projected.flags), fr:g.geometry.fragments.map((r,k) => [r[0],g.projected.rows[k],r[2]])}, n.cells);
if (h.conflicts.length) throw Error('native root contradicted by initial incidence');
const D = new Map(base);
for (const [d,t] of n.cells) D.set(d,t);
const glue = translatedFragmentScreen(g.geometry.fragments.map((r,k) => [r[0],h.rows[k],r[2]]), h.flags);
let compulsory = h.rows[2], physical = h.flags.subarray(2*g.N, 3*g.N), result;
let clauses = g.context.clauses, propagate = g.context.propagate;
if (mode === 'pair') {
  const m = g.nv.find(v => v.id.join(',') === pairText);
  if (!m) throw Error('unregistered nonnative pair');
  const x = signedPhysicalProjection({graph:{A:g.A},original:D},
      {F:Uint8Array.from(physical),fr:[[[],compulsory,[]]]}, m.cells);
  if (x.conflicts.length) throw Error('nonnative root contradicted by initial incidence');
  compulsory = x.rows[0];
  physical = x.flags;
  for (const [d,t] of m.cells) {
    if (D.has(d) && D.get(d)!==t) throw Error('incompatible assignments');
    D.set(d,t);
  }
} else {
  if (pairText !== 'none') throw Error('unexpected nonnative input to native-only search');
  clauses = [...local('native4662-bare-signed-clauses-001.json').rows,
             ...local('native4662-bare-signed-clauses-002.json').rows, ...clauses];
  propagate = implicationPropagation(propagatePoint,g.edges);
}
const allowed=Uint8Array.from(physical, x => x===2 ? 0 : 1);
const ctx={...g.context, initial:D, absolute:g.abs, allowed, glue, clauses, propagate};
const root={signs:[],points:compulsory};
if (archived) {
  const rows=archived.rows ?? [archived];
  const expected=rows.find(r=>mode==='native' ? r.id===n.id : r.id.join(',')===pairText);
  if (!expected || !expected.nodes.length) throw Error('expected tree is absent');
  const queue=[[]];
  let ambient=0, joins=0;
  for (const record of expected.nodes) {
    const path=queue.pop();
    if (JSON.stringify(path)!==JSON.stringify(record.path)) throw Error('missing or displaced tree node');
    const witness=record.end?.[0]==='ambient-overflow' ? record.end[1] : null;
    const isolated={...ctx,probe:(A,signs)=>{
      if (!witness) return {witnesses:[]};
      const receipt=replayAmbientWitness(A,signs,witness);
      ambient++; joins+=receipt.signed_steps;
      return {witnesses:[witness]};
    }};
    const [actual]=signedPlaneFrontier(isolated,root,[path],1).nodes;
    if (JSON.stringify(actual)!==JSON.stringify(record)) throw Error('node mismatch '+JSON.stringify(path));
    if (actual.options) for (const v of [...actual.options].reverse()) queue.push([...path,[actual.axis,v]]);
    if (actual.end==='complete-internal-pair-table') throw Error('unexpected internal plane');
  }
  if (queue.length) throw Error('incomplete interval');
  writeFileSync(output,JSON.stringify({native:n.id,D1380:n.t,nonnative:pairText,checked:expected.nodes.length,ambient,joins,pending:0})+'\n');
  console.log(readFileSync(output,'utf8').trim());
  process.exit(0);
}
const ans=signedPlaneFrontier(ctx,root,prior,limit);
result={native:n.id,D1380:n.t,nonnative:pairText,required:compulsory,
        allowed:allowed.reduce((a,b)=>a+b,0),...ans};
writeFileSync(output,JSON.stringify(result)+'\n');
console.log(JSON.stringify({native:n.id,D1380:n.t,nonnative:pairText,
  visited:ans.nodes.length,pending:ans.pending.length,
  internal:ans.nodes.filter(v=>v.end==='complete-internal-pair-table').length}));
