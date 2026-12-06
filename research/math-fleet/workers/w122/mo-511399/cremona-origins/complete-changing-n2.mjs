import { readFileSync } from 'node:fs';
import { verifyChangingFiber } from './changing-fiber-verify.mjs';
const certificate=JSON.parse(readFileSync(new URL('./changing-n2-certificate.json',import.meta.url),'utf8'));
const parameters={coefficients:[1n,47n,3834970312n],expected:[0,24,48,137,81595112],indexExponent:160};
console.log(JSON.stringify(verifyChangingFiber(parameters,certificate),null,2));
