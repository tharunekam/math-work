import {readFileSync} from 'node:fs';
import {verifyChangingFiber} from './changing-fiber-verify.mjs';

const certificates=JSON.parse(readFileSync(new URL('./changing-n5-certificate.json',import.meta.url),'utf8'));
const b=299n, c=293765200158379n, P=b*c, S=b+c+P;
const A=81n*P*(1n+b+c)-27n*S*S;
const B=729n*P*P-243n*P*S*(1n+b+c)+54n*S**3n;
const delta=-4n*A**3n-27n*B**2n;
if (delta<=0n || delta>=3n*10n**102n || A*A>=10n**72n) throw Error('Height bounds');
const report=verifyChangingFiber({
  coefficients:[1n,b,c], expected:[0,195,255,893,982492308221],
  extraLocalModuli:[353,3527], indexExponent:192,
},certificates);
console.log(JSON.stringify(report));
