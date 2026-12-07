import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';

const here = dirname(fileURLToPath(import.meta.url));
const read = name => readFileSync(join(here, name), 'utf8');
const sha = (algorithm, value) => createHash(algorithm).update(value).digest('hex');
const blob = data => sha('sha1', Buffer.concat([Buffer.from('blob ' + data.length + '\0'), data]));
const [rPath, jinPath] = process.argv.slice(2);
if (!rPath || !jinPath) throw Error('Pass the two original stock Lean source paths');
const r = readFileSync(rPath), j = readFileSync(jinPath);
const expected = ['8cef00d238dafc476e6d451a3b4e9a72dc8e6344', '0ee3d707e4c2a7ee8e78439c15d9b2b0d997bc13'];
if (blob(r)!==expected[0] || blob(j)!==expected[1]) throw Error('Stock Git blob mismatch');
const rsrc = r.toString('utf8'), jsrc = j.toString('utf8');
const start = rsrc.indexOf('  -- Step 3: Partition V', rsrc.indexOf('theorem five_mul_indep_lt_two_mul_card'));
const end = rsrc.indexOf('    exact hfinal', start) + '    exact hfinal\n'.length;
const shared = rsrc.substring(start, end);
if (start < 0 || shared.split('\n').length - 1 !== 246 || !read('FiniteRazborov.lean').includes(shared)) {
  throw Error('Changed independent-set counting proof');
}
const startJ=jsrc.indexOf('  have hsum_eq :',jsrc.indexOf('lemma grotzsch_min_deg_le'));
const endJ=jsrc.indexOf('  have hsum_le :',startJ);
if(!read('GrotzschPhysical.lean').includes(jsrc.slice(startJ,endJ))) throw Error('Changed original Jin degree double count');
const names=['GrotzschPatterns.lean','GrotzschMarking.lean','GrotzschFifteen.lean','GrotzschTightRows.lean','GrotzschPhysical.lean','GrotzschCutCensus.lean','FiniteRazborov.lean'];
for(const n of names)if(/^\s*(?:axiom\s|sorry\b|admit\b)|\bnative_decide\b/m.test(read(n))) throw Error('Unexpected proof shortcut in '+n);
console.log(JSON.stringify({stock_git_blobs:expected,verbatim_counting_lines:shared.trimEnd().split('\n').length,
  sources:Object.fromEntries(names.map(n=>[n,sha('sha256',read(n))])),state:'source provenance only'}, null, 2));
