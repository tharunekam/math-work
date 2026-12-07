import {readFileSync} from 'node:fs';
import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import {pricePrincipalRegion} from './price-principal-region.mjs';

const cases=[
  ['principal-copositivity-example.json',50,100],
  ['component-example-40.json',65,90],
  ['component-example-43.json',65,90]
];
for(const [name,cap,iters] of cases){
  const source=JSON.parse(readFileSync(new URL(name,import.meta.url)));
  const result=pricePrincipalRegion(physicalAdj(),source.sites,source.rays,{cap,iters});
  if(!result.proof || JSON.stringify(result.proof)!==JSON.stringify(source.portfolio))throw Error('different original lottery for '+name);
  console.log(JSON.stringify({name,rays:source.rays.length,selectors:result.proof.terms.length,...result.stats}));
}
