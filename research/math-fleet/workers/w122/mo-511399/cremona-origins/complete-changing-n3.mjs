import { readFileSync } from 'node:fs';
import { verifyChangingFiber } from './changing-fiber-verify.mjs';
const certificate=JSON.parse(readFileSync(new URL('./changing-n3-certificate.json',import.meta.url),'utf8'));
const parameters={coefficients:[1n,107n,588539923627n],expected:[0,63,99,317,5500373117],indexExponent:175,compactIndices:[17,23]};
console.log(JSON.stringify(verifyChangingFiber(parameters,certificate),null,2));
