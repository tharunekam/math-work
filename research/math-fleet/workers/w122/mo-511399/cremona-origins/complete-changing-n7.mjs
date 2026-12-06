import {readFileSync} from 'node:fs';
import {verifyChangingFiber} from './changing-fiber-verify.mjs';

const certificates=JSON.parse(readFileSync(new URL('./changing-n7-certificate.json',import.meta.url),'utf8'));
const b=587n, c=17034164864536747n, P=b*c, S=b+c+P;
const A=81n*P*(1n+b+c)-27n*S*S;
const B=729n*P*P-243n*P*S*(1n+b+c)+54n*S**3n;
const delta=-4n*A**3n-27n*B**2n;
if (delta<=0n || delta>=10n**115n || A*A>=10n**80n) throw Error('Height bounds');
const report=verifyChangingFiber({
  coefficients:[1n,b,c], expected:[0,399,483,1757,29019020212157],
  indexExponent:215, extraLocalModuli:[281], valuationPrimes:[15919],
},certificates);
console.log(JSON.stringify(report));
