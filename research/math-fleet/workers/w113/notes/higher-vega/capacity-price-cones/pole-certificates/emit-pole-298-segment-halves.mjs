import {readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {physicalAdj, witnessData} from './verify-pole-physical-skeleton.mjs';

const src = process.argv[2];
const graph = physicalAdj();
const original = JSON.parse(readFileSync(join(src,'original.json')));
if (JSON.stringify(graph) !== JSON.stringify(original.G)) throw Error('physical graph mismatch');
const halves = new Uint16Array(16 * original.V.length);
original.V.forEach((v,i) => halves.set(witnessData(v,graph).z,16*i));
writeFileSync(join(src,'direct-half.u16'),Buffer.from(halves.buffer));
