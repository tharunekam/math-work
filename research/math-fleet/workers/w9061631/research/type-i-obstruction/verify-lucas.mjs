import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

if(process.argv.length!==4)throw Error('Usage: node verify-lucas.mjs example.json original-10^17-H1.lean');
const c=JSON.parse(readFileSync(process.argv[2],'utf8')),source=readFileSync(process.argv[3]);
if(createHash('sha1').update('blob '+source.length+'\0').update(source).digest('hex')!=='9c78093bf412e4fa2a8687225d213d55b94c8525')throw Error('Expected the authenticated registered candidate');
const text=source.toString('utf8'),fs=text.slice(text.indexOf('private def families'),text.indexOf('private def validFamily'));
const families=[...fs.matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(x=>x.slice(1).map(BigInt));
const masks=[...text.match(/^def masks : List .*? := \[(.*?)\]$/m)[1].matchAll(/\((\d+),(\d+)\)/g)].map(x=>x.slice(1).map(BigInt));
const p=BigInt(c.p),g=BigInt(c.g);
function pow(x,n,m){let result=1n;while(n){if(n%2n)result=result*x%m;n/=2n;x=x*x%m}return result}
function gcd(a,b){while(b){let r=a%b;a=b;b=r}return a<0n?-a:a}
let product=1n,prev=1;
for(const[q,e]of c.pMinusOneFactors){
  if(!Number.isSafeInteger(q)||q<=prev||!Number.isSafeInteger(e)||e<1)throw Error('invalid ordered factors');
  for(let d=2;d*d<=q;d++)if(q%d===0)throw Error('factor not prime');
  product*=BigInt(q)**BigInt(e);prev=q;
}
if(product!==p-1n||pow(g,product,p)!==1n)throw Error('Fermat/factorization failure');
for(const[q]of c.pMinusOneFactors)if(gcd(pow(g,product/BigInt(q),p)-1n,p)!==1n)throw Error('Pocklington factor '+q);
if(families.length!==859||masks.length!==25||p%278460n!==1n||!masks.every(([q,m])=>((m>>(p%q))&1n)===1n))throw Error('original mask input');
for(const[a,d,f]of families){if(a<=0n||d<=0n||f<=0n||(5n*a*a*d+1n)%f!==0n||(p+f)%(5n*a*d)===0n)throw Error('family test failure')}
console.log(JSON.stringify({verifiedPrimeDigits:c.p.length,verifiedFactors:c.pMinusOneFactors.length,lucasWitness:c.g,passedAllMasks:masks.length,missedAllValidOriginalFamilies:families.length}));
