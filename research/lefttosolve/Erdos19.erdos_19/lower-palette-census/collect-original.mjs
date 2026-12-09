/** Rebuild W632 exactly, then match every original to an independent canonical class. */
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { canonicalKey, extensionLayer, rowsFromKey } from './independent-census.mjs';
import { classify } from './build-independent.mjs';

const [source, output] = process.argv.slice(2);
const raw = readFileSync(source);
const blob = createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');
assert.equal(blob,'142afa1a4321b48c4c8416ea3bedc087cf9ecc78');
assert.equal(createHash('sha256').update(raw).digest('hex'),
             'ebb064c17783a6f33fad3b2d2ec14597c737ec34dfb0bebb999ae485338d17bc');
const marker = 'function complete(blocks) {';
const parts = raw.toString('utf8').split(marker);
assert.equal(parts.length,2);
const scratch = mkdtempSync(join(tmpdir(),'original-w632-'));
const expected = JSON.parse(readFileSync(new URL('./original-receipt.json',import.meta.url),'utf8'));
try {
  const modulePath = join(scratch, 'original.mjs');
  writeFileSync(modulePath,parts[0]+'\nexport {extensions,canonical};\n');
  const {extensions,canonical} = await import(pathToFileURL(modulePath).href);
  let original=[[]];
  let comparison=[[]];
  for (let rank=1; rank<=9; rank++) {
    const models = new Map();
    let edges=0;
    for (const parent of original) {
      for (const child of extensions(parent)) {
        const [key, model] = canonical(child);
        const old = models.get(key);
        if (old) assert.deepEqual(old,model);
        models.set(key,model);
        edges++;
      }
    }
    original=Array.from(models.values());
    const independent=extensionLayer(comparison);
    comparison=Array.from(independent.keys,key=>rowsFromKey(key,rank));
    assert.equal(independent.edges,edges);
    assert.equal(comparison.length,original.length);
    for (const model of original) assert(independent.keys.delete(canonicalKey(model)));
    assert.equal(independent.keys.size,0);
    if (rank<6) continue;
    const dir=join(output,'rank-'+rank);
    mkdirSync(dir,{recursive:true});
    const result=classify(original,rank,dir);
    result.extensions=edges;
    for (const [field,value] of Object.entries(expected[rank])) assert.deepEqual(result[field],value,field);
    writeFileSync(join(dir,'summary.json'),JSON.stringify(result,null,2)+'\n');
    console.log(JSON.stringify(result));
  }
} finally {
  rmSync(scratch,{recursive:true,force:true});
}
