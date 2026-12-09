import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { extensionLayer, rowsFromKey } from './independent-census.mjs';
import { coloring, fullLines, pack } from './palette-search.mjs';

const expected = {
  6: [4823, 1901, 2921, 1],
  7: [22745, 6168, 16529, 48],
  8: [88232, 15982, 71883, 367],
  9: [156964, 21196, 135148, 620],
};
const sha = data => createHash('sha256').update(data).digest('hex');
const sentinel = 1n << 39n;

function writeRow(buffer, index, word) {
  for (let b=0; b<5; b++) {
    buffer[5*index+b] = Number(word & 255n);
    word >>= 8n;
  }
  assert.equal(word,0n);
}

export function classify(rows, rank, destination) {
  mkdirSync(destination, {recursive:true});
  const tape = Buffer.alloc(5 * rows.length);
  const bank = [];
  let smaller = 0;
  let five = 0;
  let full = 0;
  let assignments = 0;
  for (let index=0; index<rows.length; index++) {
    const model = rows[index];
    assert.equal(model.length,rank);
    if (model.reduce((mask,m) => mask | m,0) !== 4095) {
      smaller++;
      writeRow(tape,index,sentinel);
      continue;
    }
    const partial = coloring(model, 5);
    if (partial.colors) {
      five++;
      writeRow(tape,index,pack(partial.colors,3));
      continue;
    }
    const lines = fullLines(model);
    const complete = coloring(lines, 12, true);
    assert(complete.colors, "no twelve-color witness: " + JSON.stringify(model));
    writeRow(tape,index,sentinel+1n+BigInt(full));
    bank.push([model,pack(complete.colors,4).toString()]);
    full++;
    assignments += lines.length;
  }
  const counts = [rows.length, smaller, five, full];
  if (expected[rank]) assert.deepEqual(counts,expected[rank]);
  const modelText = rows.map(r=>JSON.stringify(r)).join('\n')+'\n';
  const bankText = bank.map(r=>JSON.stringify(r)).join('\n')+'\n';
  writeFileSync(join(destination,'models.ndjson'),modelText);
  writeFileSync(join(destination,'palette-witnesses.bin'),tape);
  writeFileSync(join(destination,'twelve-color-bank.ndjson'),bankText);
  writeFileSync(join(destination,'models.txt'),bank.map(r=>r[0].join(' ')).join('\n')+'\n');
  writeFileSync(join(destination,'codes.txt'),bank.map((r,i)=>i+' '+r[1]).join('\n')+'\n');
  const result = {rank,models:rows.length,smaller_support:smaller,five_colorable:five,
    twelve_color_tables:full,block_assignments:assignments,model_sha256:sha(modelText),
    tape_sha256:sha(tape),bank_sha256:sha(bankText)};
  writeFileSync(join(destination,'summary.json'),JSON.stringify(result,null,2)+'\n');
  return result;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [output, rankArg="9"] = process.argv.slice(2);
  const last = Number(rankArg);
  assert(output && Number.isInteger(last) && last >= 6 && last <= 11);
  mkdirSync(output,{recursive:true});
  let rows = [[]];
  for (let rank=1; rank<=last; rank++) {
    const {keys,edges} = extensionLayer(rows);
    rows = Array.from(keys,key=>rowsFromKey(key,rank));
    if (rank < 6) continue;
    const result = classify(rows,rank,join(output,'rank-'+rank));
    result.extensions = edges;
    if (rank <= 9) {
      const frozen = new URL('./banks/rank-'+rank+'.ndjson',import.meta.url);
      assert.equal(sha(readFileSync(frozen)),result.bank_sha256);
    }
    console.log(JSON.stringify(result));
  }
}
