import {readFileSync} from 'node:fs';
import {verifyChangingFiber} from './changing-fiber-verify.mjs';

const certificates=JSON.parse(readFileSync(new URL('./changing-n6-certificate.json',import.meta.url),'utf8'));
const b=431n, c=2656355669720680n, P=b*c, S=b+c+P;
const A=81n*P*(1n+b+c)-27n*S*S;
const B=729n*P*P-243n*P*S*(1n+b+c)+54n*S**3n;
const delta=-4n*A**3n-27n*B**2n;
if (delta<=0n || delta>=7n*10n**108n || A*A>=10n**76n) throw Error('Height bounds');
const report=verifyChangingFiber({
  coefficients:[1n,b,c], expected:[0,288,360,1289,6163238212808],
  extraLocalModuli:[79], baseLimit:12000, indexExponent:199,
},certificates);
console.log(JSON.stringify(report));
