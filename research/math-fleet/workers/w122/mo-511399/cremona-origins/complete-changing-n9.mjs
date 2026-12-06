import {readFileSync} from 'node:fs';
import {verifyChangingFiber} from './changing-fiber-verify.mjs';

const certificates=JSON.parse(readFileSync(new URL('./changing-n9-certificate.json',import.meta.url),'utf8'));
const b=971n, c=350802824896851115n, P=b*c, S=b+c+P;
const A=81n*P*(1n+b+c)-27n*S*S;
const B=729n*P*P-243n*P*S*(1n+b+c)+54n*S**3n;
const delta=-4n*A**3n-27n*B**2n;
if (delta<=0n || delta>=10n**123n || A*A>=10n**86n) throw Error('Height bounds');
const report=verifyChangingFiber({
  coefficients:[1n,b,c], expected:[0,675,783,2909,361279943251133],
  indexExponent:216,
},certificates);
console.log(JSON.stringify(report));
