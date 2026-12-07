import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { literals } from '../../block-certificate/assembly.mjs';
import { literalBytes, run as replay } from './read-lean.mjs';

const read = name => readFileSync(new URL(name, import.meta.url),'utf8');
const hash = text => createHash('sha256').update(text).digest('hex');

function replaceOnce(source, from, to) {
  if (!source.includes(from) || source.indexOf(from) !== source.lastIndexOf(from))
    throw Error('Expected one source occurrence: ' + from.slice(0,70));
  return source.replace(from,to);
}

function body(source) {
  return source.replace(/^import [^\n]+\n/gm,'')
    .replace(/^#print axioms [^\n]+\n?/gm,'').trim()+'\n';
}

function memoAdvice(source) {
  const word = 'List W402.MatrixSwap.Step';
  let result = body(source)
    .replaceAll('(image : Nat → Nat)', '(image : '+word+')')
    .replaceAll('Action Board (Nat → Nat)', 'Action Board ('+word+')')
    .replaceAll('Program Board (Nat → Nat)', 'Program Board ('+word+')')
    .replaceAll('sparseEither','matrixValid');
  return replaceOnce(result,'inductive Advice where',
    'def matrixValid (small large : Board) (word : List W402.MatrixSwap.Step) : Bool :=\n'+
    '  W402.MatrixSwap.copyCheck word small.size large.size small.bits large.bits\n\ninductive Advice where');
}

function byteReader(source, high) {
  let result = replaceOnce(body(source),'  first : Nat → Nat\n  middle : Nat → Nat\n  last : Nat → Nat','  swaps : Nat → Nat');
  const start = result.indexOf('def embeddingBits ');
  const stop = result.indexOf('def read ',start);
  if (start < 0 || stop <= start) throw Error('Embedding decoder boundaries');
  const decoder = `def decodeStep (code : Nat) : W402.MatrixSwap.Step :=
  let hi := (0x${high} >>> (5*code)) &&& 31
  let lo := code - hi*(hi-1)/2
  if good : lo < hi ∧ hi < 22 then
    ⟨⟨lo, Nat.lt_trans good.1 good.2⟩, ⟨hi, good.2⟩, good.1⟩
  else
    ⟨0, 1, by decide⟩

def readSteps (words : Nat → Nat) : Nat → Nat → List W402.MatrixSwap.Step
  | _, 0 => []
  | atByte, n+1 => decodeStep (byte words atByte) :: readSteps words (atByte+1) n

def embeddingWord (data : Bytes) (number : Nat) : List W402.MatrixSwap.Step :=
  let entry := bitsAt data.entries (19*number) 19
  readSteps data.swaps (entry >>> 5) (entry &&& 31)

`;
  result = result.slice(0,start)+decoder+result.slice(stop);
  return replaceOnce(result,
    '    let changes := embeddingBits data number\n    let mapped := fun vertex => vertex ^^^ ((changes >>> (5*vertex)) &&& 31)',
    '    let mapped := embeddingWord data number');
}

function semanticBridge(source) {
  let result = replaceOnce(body(source),
    '(image : Nat → Nat) (ok : sparseEither old next image = true)',
    '(image : List W402.MatrixSwap.Step) (ok : matrixValid old next image = true)');
  result = replaceOnce(result,'    have original := sparseEither_sound old next image ok\n','');
  return result.replaceAll('placement.eitherCopy image original','matrix_copy_placement placement image ok');
}

function removeObsoleteChecker(source, expected) {
  const start = source.indexOf('namespace W402.GrowthProgram\nopen W402.EndpointMasks W402.RowClasses\n\ndef allSetBits');
  const end = source.indexOf('namespace W402.OrientedMemo',start);
  if (start < 0 || end <= start) throw Error('Former sparse-checker boundaries');
  const removed = source.slice(start,end);
  const next = source.slice(0,start)+source.slice(end);
  const names = [...removed.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]);
  if (JSON.stringify(names) !== JSON.stringify(expected) || names.some(n => new RegExp('\\b'+n+'\\b').test(next)))
    throw Error('Unexpected live references to removed sparse checker');
  return next;
}

const receipt = JSON.parse(read('source.json'));
const prior = read('../../complete-closure/candidate.lean');
if (hash(prior) !== receipt.baseline.sha256) throw Error('Prior proof SHA-256');
const priorFields = ['instructions','units','roots','retained','tags'];
const lengths = Object.fromEntries(priorFields.map(k => [k,receipt.decoders[k]]));
const bytes = literalBytes(prior,lengths);
bytes.entries = [...Buffer.from(read('../word-headers.hex').trim(),'hex')];
bytes.swaps = [...Buffer.from(read('../word-pool.hex').trim(),'hex')];
const schema = JSON.parse(read('../encoding.json'));
const high = schema.encoding.triangular_high_hex;
const memo = memoAdvice(read('../../block-certificate/BlockMemo.lean'));
const data = byteReader(read('../../packed-images/BlockData.lean'),high);
const world = semanticBridge(read('../../packed-images/BlockWorld.lean'));
const helpers = ['MatrixSwap','MatrixCopy','MatrixBridge'].map(name => body(read('../'+name+'.lean')));
const tables = replaceOnce(literals(bytes,[{nodes:1}]).data,
  '⟨instructions, units, roots, retained⟩','⟨instructions, units, roots, retained, tags, entries, swaps⟩');
const start = prior.indexOf('namespace W402.BlockMemo\nopen W402.GrowthProgram W402.MemoProof');
const tableStart = prior.indexOf('namespace W402.BlockNumbers\n',start);
const firstProof = prior.indexOf('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem p0',tableStart);
if (start < 0 || tableStart <= start || firstProof <= tableStart) throw Error('Certificate boundary');
const suffix = prior.slice(firstProof);
if (hash(suffix) !== receipt.coverage_and_conclusion_sha256) throw Error('Coverage or final declaration');
const combined = prior.slice(0,start)+[...helpers,memo,data,world].join('\n')+'\n'+tables+suffix;
const candidate = removeObsoleteChecker(combined,receipt.retired_unreferenced);
if (hash(candidate) !== receipt.source_sha256 || candidate !== read('candidate.lean'))
  throw Error('Regenerated proof differs');
replay();
