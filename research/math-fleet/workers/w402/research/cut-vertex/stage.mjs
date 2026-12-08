import {mkdirSync, readFileSync, writeFileSync, copyFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';

const [, , workerRoot, target] = process.argv;
const inputs = join(workerRoot, 'research/cut-vertex');
const read = relative => readFileSync(join(workerRoot, relative), 'utf8');
const frozenSource = read('longest-path/complete/stream/numeric/cache/fixed/accelerated/candidate.lean');
const dependencies = [
  'abbrev Dyadic',
  'theorem missing_neighbor',
  'theorem reduce_disconnected',
  'theorem loss_at_most_one',
  'theorem delete_small_defect',
  'theorem one_sparse_side',
  'theorem one_boundary_reduction',
];

function extractDeclaration(start) {
  const location = frozenSource.search(new RegExp('\\n' + start + '(?=\\s)'));
  if (location < 0) throw Error('missing declaration: ' + start);
  const begin = location + 1;
  const boundaries = ['\ntheorem ', '\nprivate theorem ', '\nend W402', '\nabbrev ', '\ndef '];
  const ends = boundaries
    .map(token => frozenSource.indexOf(token, begin + start.length + 1))
    .filter(index => index >= 0);
  return frozenSource.slice(begin, Math.min(...ends)).trim();
}

const imports = [
  'Mathlib.Combinatorics.SimpleGraph.CycleGraph',
  'Mathlib.Combinatorics.SimpleGraph.Copy',
  'Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected',
  'Mathlib.Combinatorics.SimpleGraph.Finite',
  'Mathlib.Data.Finset.Card',
  'Mathlib.Tactic',
];
const basis = imports.map(name => 'import ' + name).join('\n')
  + '\n\nnamespace W402\nopen SimpleGraph\n\n'
  + dependencies.map(extractDeclaration).join('\n\n') + '\n\nend W402\n\n'
  + dependencies.slice(1).map(d => '#print axioms W402.' + d.split(' ')[1]).join('\n') + '\n';
const bridge = 'import DisconnectedReduction\n'
  + read('lean/BridgeReduction.lean').split('\n').filter(row => !row.startsWith('import ')).join('\n')
  + '\n#print axioms W402.one_bridge_side\n#print axioms W402.cut_side_reduce\n';
const modules = {DisconnectedReduction: basis, BridgeReduction: bridge, CutVertex: read('lean/CutVertex.lean'), DegreeDomains: read('lean/DegreeDomains.lean'), ThreeRows: read('lean/ThreeRows.lean')};
const manifest = JSON.parse(readFileSync(join(inputs, 'kernel-inputs.json'), 'utf8'));
mkdirSync(join(target, 'sources'), {recursive: true});
mkdirSync(join(target, 'local-balls'), {recursive: true});
for (const [name, source] of Object.entries(modules)) {
  const sha = createHash('sha256').update(source).digest('hex');
  if (sha !== manifest[name].sha256) throw Error('source hash mismatch for ' + name);
  writeFileSync(join(target, manifest[name].path), source);
}
copyFileSync(join(inputs, 'kernel-inputs.json'), join(target, 'local-balls/kernel-inputs.json'));
copyFileSync(join(workerRoot, 'local-balls/verify_modules.py'), join(target, 'local-balls/verify_modules.py'));
