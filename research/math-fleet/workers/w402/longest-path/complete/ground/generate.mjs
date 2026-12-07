import {readFileSync, writeFileSync, mkdirSync} from 'node:fs';
import {resolve} from 'node:path';
import {unpackWire} from '../direct/packed/wire.mjs';
import {expandBank} from '../direct/packed/permutations.mjs';
import {verifyDirect} from '../direct/verify.mjs';

export function decode(order, wire, bank) {
  const rows = [];
  let at = 0;
  while (at < bank.length) {
    const size = bank[at++];
    let word = 0n;
    const bytes = Math.ceil(5 * size / 8);
    for (let j = 0; j < bytes; j++) word += BigInt(bank[at++]) << BigInt(8 * j);
    if (word >> BigInt(5 * size)) throw Error('nonzero permutation padding');
    rows.push(word);
  }
  at = 0;
  function read() {
    let sum = 0, multiplier = 1;
    for (let j = 0; j < 8; j++) {
      if (at >= wire.length) throw Error('truncated instruction');
      const byte = wire[at++];
      sum += (byte & 127) * multiplier;
      if (byte < 128) return sum;
      multiplier *= 128;
    }
    throw Error('large integer');
  }
  const tokens = [], retained = new Set(), multiple = new Map(), original = [];
  while (at < wire.length) {
    const here = tokens.length, op = wire[at++];
    if (op === 23) {
      const delta = read(), id = read();
      if (delta < 1 || delta > here || id >= rows.length || id >= 16384) throw Error('invalid reference');
      tokens.push(32n * BigInt(16384 * delta + id));
      retained.add(here - delta);
      original.push({delta, id});
    } else {
      const pivot = op >= 50 ? op - 50 : op >= 26 ? op - 26 : op - 2;
      const count = op >= 50 ? read() : Number(op >= 26);
      if (pivot < 0 || pivot >= 21) throw Error('unexpected pivot or geometric close');
      const ids = Array.from({length: count}, read);
      if (ids.some(id => id >= rows.length || id + 1 >= 16383)) throw Error('invalid path row');
      const argument = count === 0 ? 0 : count === 1 ? ids[0] + 1 : 16383;
      if (count > 1) multiple.set(here, ids);
      tokens.push(BigInt(pivot + 1 + 32 * argument));
      original.push({pivot, ids});
    }
  }
  // Independently read back every proposed Lean instruction. For a named
  // endpoint its exact oriented prefix has order-1 entries and ends at it.
  let paths = 0, copies = 0;
  for (let pos = 0; pos < tokens.length; pos++) {
    const t = Number(tokens[pos]), tag = t % 32, arg = Math.floor(t / 32), step = original[pos];
    if (tag === 0) {
      if (step.delta !== Math.floor(arg / 16384) || step.id !== arg % 16384 ||
          !retained.has(pos - step.delta)) throw Error('reference roundtrip');
      copies++;
      continue;
    }
    const ids = arg === 0 ? [] : arg === 16383 ? multiple.get(pos) : [arg - 1];
    if (tag - 1 !== step.pivot || ids.join(',') !== step.ids.join(',')) throw Error('pivot roundtrip');
    for (const id of ids) {
      const word = rows[id], path = Array.from({length: order}, (_, i) => Number((word >> BigInt(5*i)) & 31n));
      if (new Set(path).size !== order || path.some(v => v >= order)) throw Error('path support');
      const ends = [path[0], path[order-1]];
      if (step.pivot < order && !ends.includes(step.pivot)) throw Error('named pivot not exposed');
      for (const endpoint of ends) {
        const front = endpoint === path[0] ? path.slice(1).reverse() : path.slice(0,-1);
        if (![path.join(','),path.slice().reverse().join(',')].includes(front.concat(endpoint).join(',')))
          throw Error('oriented prefix');
      }
      paths++;
    }
  }
  return {tokens, rows, multiple, retained, paths, copies};
}

function table(name, values) {
  const width = Math.max(1,...values.map(v=>v.toString(2).length));
  const size = 32, mask = (1n << BigInt(width)) - 1n;
  const chunks = [];
  for (let k = 0; k < values.length; k += size) {
    let word = 0n;
    for (let j = 0; j < size && k+j < values.length; j++) word |= values[k+j] << BigInt(width*j);
    for (let j = 0; j < size && k+j < values.length; j++)
      if (((word >> BigInt(width*j)) & mask) !== values[k+j]) throw Error('table packing');
    chunks.push('0x'+word.toString(16));
  }
  function lookup(lo, hi) {
    if (lo>=hi) return '0';
    if (lo+1===hi) return chunks[lo];
    const mid = (lo+hi)>>>1;
    return '(if page < '+mid+' then '+lookup(lo,mid)+' else '+lookup(mid,hi)+')';
  }
  const page = chunks.length>1 ? '  let page := i / 32\n' : '';
  return 'private def '+name+' (i : Nat) : Nat :=\n'+page+'  let word : Nat := '+lookup(0,chunks.length)+'\n  Ground.digit '+width+' word (i % 32)\n';
}

export function moduleSource(order, data) {
  const tag = String(order).padStart(2,'0');
  const saved = data.tokens.map((_,i)=>data.retained.has(i)?1n:0n);
  const multi = [...data.multiple].map(([position,ids])=>'  | '+position+' => ['+ids.join(',')+']').join('\n');
  const multiple = multi ? 'private def multiple : Nat → List Nat\n'+multi+'\n  | _ => []' : 'private def multiple (_ : Nat) : List Nat := []';
  const exports = 'W402.LongestPath.Ground'+tag;
  return 'import GroundInput\n\nnamespace '+exports+'\nopen W402.LongestPath\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'+
    table('instruction',data.tokens)+'\n'+table('bank',data.rows)+'\n'+table('save',saved)+'\n'+multiple+
    '\n\ndef input : Ground.Input := ⟨instruction, bank, multiple, fun i => save i == 1⟩\n\ntheorem checked : (Ground.run '+order+' input).isSome = true := by\n  decide +kernel\n\nend '+exports+'\n\n#print axioms '+exports+'.checked\n';
}

export function finalSource() {
  const orders=Array.from({length:19},(_,i)=>i+3),tag=n=>String(n).padStart(2,'0');
  const imports=['import PathFinal',...orders.map(n=>'import Ground'+tag(n))].join('\n');
  return imports+'\n\nnamespace W402.LongestPath\nopen SimpleGraph\n\nprivate def groundInput : Nat → Ground.Input\n'+
    orders.map(n=>'  | '+n+' => Ground'+tag(n)+'.input').join('\n')+'\n  | _ => Ground03.input\n\n'+
    'private theorem instances (order : Nat) (lower : 3 ≤ order) (upper : order ≤ 21) :\n    (Ground.run order (groundInput order)).isSome = true := by\n  interval_cases order\n'+
    orders.map(n=>'  · exact Ground'+tag(n)+'.checked').join('\n')+'\n\n'+
    'theorem bounded_two_defects : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),\n'+
    '    3 ≤ Fintype.card V → Fintype.card V ≤ 21 → M.card ≤ 2 →\n    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →\n    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by\n'+
    '  apply bounded_two_defects_of_wire 16 128 (fun order => (groundInput order).retain)\n    (fun order => Ground.read order (groundInput order))\n  intro order lower upper\n  exact Ground.exists_of_complete order (groundInput order) (instances order lower upper)\n\n'+
    'end W402.LongestPath\n\n#print axioms W402.LongestPath.bounded_two_defects\n';
}

export function generate(out) {
  mkdirSync(out,{recursive:true});
  const metadata=JSON.parse(readFileSync(new URL('../direct/packed/manifest.json',import.meta.url)));
  const report=[];
  for(const actual of metadata.orders) {
    const n=actual.order,tag=String(n).padStart(2,'0');
    const packed=JSON.parse(readFileSync(new URL('../direct/packed/order'+tag+'.json',import.meta.url)));
    const wire=unpackWire(Buffer.from(packed.wire,'base64')),bank=expandBank(n,Buffer.from(packed.bank,'base64'));
    const proof=verifyDirect(n,wire,bank),data=decode(n,wire,bank);
    if(data.tokens.length!==actual.nodes || data.paths!==actual.paths || data.copies!==actual.embeddings ||
       proof.cycle_queries!==actual.cycle_queries)throw Error('inconsistent physical proof');
    const source=moduleSource(n,data);
    writeFileSync(resolve(out,'Ground'+tag+'.lean'),source);
    report.push({order:n,nodes:data.tokens.length,permutations:data.rows.length,paths:data.paths,copies:data.copies,
      saved:data.retained.size,source_bytes:Buffer.byteLength(source)});
  }
  writeFileSync(resolve(out,'GroundFinal.lean'),finalSource());
  return report;
}
if(process.argv[1] && import.meta.url.endsWith('/'+process.argv[1].split(/[\\/]/).pop())) {
  if(!process.argv[2])throw Error('output directory required');
  console.log(JSON.stringify(generate(resolve(process.argv[2])),null,2));
}
