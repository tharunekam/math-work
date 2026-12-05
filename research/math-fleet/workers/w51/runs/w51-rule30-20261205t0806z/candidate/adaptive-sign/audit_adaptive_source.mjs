import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

function check(source, parent, physical, sha256) {
  function tree(name) {
    const code = source.split('def '+name+' : Plan :=')[1].split('\n\n')[0];
    const tokens = code.match(/q|E|W|\d+|[()]/g);
    let index = 0;
    function take() {
      const token = tokens[index++];
      if (token === 'W' || token === 'E') return token === 'W';
      if (token === '(') {
        const term = take();
        if (tokens[index++] !== ')') throw Error('unclosed decision branch');
        return term;
      }
      if (token !== 'q') throw Error('unexpected decision token ' + token);
      const age = Number(tokens[index++]);
      return [age, take(), take()];
    }
    const parsed = take();
    if (index !== tokens.length) throw Error('trailing decision tokens');
    return parsed;
  }
  for (const [name, field] of [['anyOrder','stored_record_tree'],['chronological','chronological_tree']]) {
    if (JSON.stringify(tree(name)) !== JSON.stringify(physical[field])) throw Error('tree mismatch');
  }
  const width = 2**19, l = [1], e = [1];
  for (let t=0;t<275;t++) {
    const a=l[t], b=e[t];
    l.push(((a<<2) ^ (a | (a<<1))) % width);
    e.push((b ^ ((b<<1) | (b<<2))) % width);
  }
  function record(rows,d) {
    return Array.from({length:19},(_,r)=>((rows[d+r]>>r)&1)*(2**r)).reduce((a,b)=>a+b);
  }
  const block=source.split('private def witnesses : List (ℕ × List ℕ) := [')[1].split('private def checks')[0];
  const entries=[...block.matchAll(/⟨(\d+), (\[[\d, ]+\])⟩/g)].map(m=>[Number(m[1]),JSON.parse(m[2])]);
  if (JSON.stringify(entries.map(e=>e[0]))!==JSON.stringify(physical.lower_bound_eastern_radii)) throw Error('radii mismatch');
  for (const [position, ages] of entries) {
    const mask=ages.reduce((total,r)=>total+2**r,0);
    if (mask!==(record(l,4)^record(e,position))) throw Error('difference ages');
  }
  return {source_sha256:sha256(source),prerequisite_sha256:sha256(parent),
    physical_reference:'physical-replay.json',decision_trees_matched:2,
    lower_bound_rows_matched:entries.length,...physical,kernel_checked:false};
}

const read = name => readFileSync(new URL(name,import.meta.url),'utf8');
const sha = text => createHash('sha256').update(text).digest('hex');
const report=check(read('../../../w51-rule30-20261205t0202z/lean/Rule30AdaptiveSign.lean'),read('../../../w51-rule30-20261205t0202z/lean/Rule30ArrivalSign.lean'),JSON.parse(read('physical-replay.json')),sha);
console.log(JSON.stringify(report,null,2));
