import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

const expected = [
  "b1ee009fc18680ba71e306702ca772702cd0d30d",
  "9fa2239d696d5e508e6769440e74e196bbe4259b",
  "9279f2628c24d23d37f21caef9ac54d40c1644aa",
  "73cb08903587f97f6841ea03c31fcba970c86008",
  "849d3c46a95b87a1a07993a8dd595ffc42c94bd8"
];

export function inputTables() {
  return expected.map((blob, index) => {
    const file = new URL('../receipts/thirteen-ten-core-words/ten-core-' + index + '.tsv', import.meta.url);
    const raw = readFileSync(file);
    const hash = createHash('sha1').update('blob ' + raw.length + '\0').update(raw).digest('hex');
    if (hash !== blob) throw Error('Changed input table ' + index + ': ' + hash);
    return raw.toString('utf8');
  });
}
