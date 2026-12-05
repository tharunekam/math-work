import { ellipticRatios, latticeLower } from './archimedean_tools.mjs';
import { readFileSync } from 'node:fs';
const data = JSON.parse(readFileSync(new URL('./rank-five-certificate.json', import.meta.url), 'utf8'));
data.coefficients = ["1","119191","1183924204"];
const ratios = ellipticRatios(data, 1700);
const runs = [[865,140],[345,55]].map(([s,h]) => latticeLower(ratios,s,h));
process.stdout.write(JSON.stringify({parameter: 9932, rank: 5, runs}, null, 2)+'\n');
