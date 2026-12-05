"use strict";

// Emit independent sound row theorems. Each input row is [state, witness].
function emitRows(rows) {
  const ns = 'MathFleet.W114';
  const factors = st => '{' + st.X.join(', ') + '}';
  const args = st => [st.b, st.c, st.D, factors(st)].join(' ');
  const name = st => [st.level, st.b, st.c, st.D, ...st.X].join('_');
  const goal = st => 'Derives ' + st.level + ' ' + args(st);
  const mk = st => 'State.mk ' + args(st);
  const set = children => children.length ? '{' + children.map(mk).join(', ') + '}' : '∅';
  const price = (st,w) => {
    const frequency = new Map();
    for (const value of w.costs) frequency.set(value,1+(frequency.get(value)||0));
    const common = [...frequency].sort((x,y)=>y[1]-x[1])[0]?.[0] ?? 0;
    const prefix = st.X.flatMap((p,i)=>w.costs[i]===common?[]:['if f = '+p+' then '+w.costs[i]+' else ']).join('');
    return '(fun '+(prefix?'f':'_')+' => (('+prefix+common+' : ℚ) / '+w.scale+'))';
  };
  const parts = ['import MathFleet.W114.OneStep','', 'open Finset','', 'namespace '+ns,'', 'set_option maxRecDepth 32768','set_option maxHeartbeats 4000000',''];
  for(const [st,w] of rows) {
    const key = name(st);
    if(w.terminal) {
      parts.push('theorem row_'+key+' : '+goal(st)+' :=','  derive_terminal (by decide +kernel)','');
      continue;
    }
    const row = 'row_'+key;
    parts.push('theorem '+row);
    for(const [i,kid] of w.children.entries()) parts.push('    (h'+i+' : '+goal(kid)+')');
    parts.push('    : '+goal(st)+' := by');
    parts.push('  apply derive_row (z := '+w.z+') (H := '+w.H+') (e := '+w.e+')');
    parts.push('    (cost := '+price(st,w)+') (rate := ('+w.rate+' : ℚ) / '+w.scale+')');
    parts.push('    (rows := '+set(w.children)+')');
    parts.push('  · unfold Bounds','    decide +kernel','  · unfold Edges','    decide +kernel','  · intro s hs');
    if(!w.children.length) parts.push('    simp at hs');
    else {
      parts.push('    simp only [Finset.mem_insert, Finset.mem_singleton] at hs');
      if(w.children.length===1) parts.push('    subst s','    exact h0');
      else {
        parts.push('    rcases hs with '+w.children.map(()=> 'rfl').join(' | '));
        for(const [i] of w.children.entries()) parts.push('    · exact h'+i);
      }
    }
    parts.push('');
  }
  parts.push('end '+ns,'');
  return parts.join('\n');
}

module.exports = {emitRows};
if (require.main === module) {
  const fs = require("node:fs");
  const rows = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  process.stdout.write(emitRows(rows));
}
