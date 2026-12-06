import {readFileSync} from 'node:fs';
import {verifyChangingFiber} from './changing-fiber-verify.mjs';

const certificates=JSON.parse(readFileSync(new URL('./changing-n8-certificate.json',import.meta.url),'utf8'));
const b=767n, c=85036152589754692n, P=b*c, S=b+c+P;
const A=81n*P*(1n+b+c)-27n*S*S;
const B=729n*P*P-243n*P*S*(1n+b+c)+54n*S**3n;
const delta=-4n*A**3n-27n*B**2n;
if (delta<=0n || delta>=10n**119n || A*A>=10n**84n) throw Error('Height bounds');
const report=verifyChangingFiber({
  coefficients:[1n,b,c], expected:[0,528,624,2297,110868517066172],
  indexExponent:213,
},certificates);
console.log(JSON.stringify(report));
