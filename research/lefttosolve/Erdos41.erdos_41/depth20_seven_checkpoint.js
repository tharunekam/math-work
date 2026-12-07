'use strict';

function advanceRankTwenty(state, engine, milliseconds) {
  if (state.complete) return 0;
  const stopAt = Date.now() + milliseconds;
  const ceiling = (bound, rank) => Math.floor((bound[0] * rank ** 3 - 1) / bound[1]);
  function choices(row, rank) {
    const result = [];
    engine.candidates(engine.signedState(row), row.at(-1) + 1,
      ceiling(state.strict_current_cutoff, rank), x => result.push(x));
    return result;
  }
  const eighth = state.current_eighth;
  const base = [...state.prefix, eighth];
  const all = choices(base, 9);
  let visited = 0;
  for (const ninth of all) {
    if (state.completed_ninths_at_current_eighth.includes(ninth)) continue;
    const answer = engine.solve([...base, ninth], state.strict_current_cutoff, state.target);
    state.completed_ninths_at_current_eighth.push(ninth);
    state.visits += answer.nodes;
    if (answer.best) {
      state.upper_witness = answer.best;
      state.strict_current_cutoff = answer.price;
    }
    visited++;
    if (Date.now() >= stopAt) break;
  }
  const remaining = choices(base, 9).some(x => !state.completed_ninths_at_current_eighth.includes(x));
  if (!remaining) {
    const priorVisits = state.completed_eighth_subtrees.reduce((total, record) => total + record[2], 0);
    state.completed_eighth_subtrees.push([eighth, state.completed_ninths_at_current_eighth.length,
      state.visits - priorVisits, state.strict_current_cutoff.slice()]);
    const next = choices(state.prefix, 8).find(x => !state.completed_eighth_subtrees.some(r => r[0] === x));
    if (next === undefined) state.complete = true;
    else {
      state.current_eighth = next;
      state.completed_ninths_at_current_eighth = [];
      state.active_ninth_count = choices([...state.prefix, next], 9).length;
    }
  }
  return visited;
}

if (typeof module !== 'undefined') module.exports = {advanceRankTwenty};
if (typeof module !== 'undefined' && require.main === module) {
  const fs = require('node:fs');
  const {dirname, join} = require('node:path');
  const engine = require('./moving_signed_deadline_search.js');
  const [path, seconds = '150'] = process.argv.slice(2);
  if (!path || !Number.isFinite(Number(seconds)) || Number(seconds) <= 0) {
    throw Error('expected checkpoint JSON path and optional positive seconds');
  }
  const state = JSON.parse(fs.readFileSync(path, 'utf8'));
  const initialEighth = state.current_eighth;
  const wasComplete = state.complete;
  const work = advanceRankTwenty(state, engine, Number(seconds) * 1000);
  if (work > 0 || initialEighth !== state.current_eighth || wasComplete !== state.complete) {
    const temporary = join(dirname(path), '.rank20-checkpoint-' + process.pid);
    fs.writeFileSync(temporary, JSON.stringify(state, null, 2) + '\n', {flag:'wx'});
    fs.renameSync(temporary, path);
  }
  console.log(JSON.stringify({work, visits:state.visits, complete:state.complete,
    eighth:state.current_eighth, ninths:state.completed_ninths_at_current_eighth.length,
    bound:state.strict_current_cutoff}));
}
