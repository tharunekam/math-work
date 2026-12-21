import {readFileSync} from 'node:fs';
import {greedy} from './two-pass-greedy.mjs';

for (const line of readFileSync(0, 'utf8').trim().split(/\r?\n/)) {
  const {multiplier,code} = greedy(JSON.parse(line));
  process.stdout.write(JSON.stringify([multiplier,code.toString()])+'\n');
}
