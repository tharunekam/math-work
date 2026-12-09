import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const [bankPath, periodsPath, startsPath]=process.argv.slice(2);
const bank=JSON.parse(readFileSync(bankPath,'utf8'));
const periods=JSON.parse(readFileSync(periodsPath,'utf8'));
const starts=JSON.parse(readFileSync(startsPath,'utf8'));
if(createHash('sha256').update(JSON.stringify(bank)).digest('hex')!==starts.familyBankDigest)throw Error('Family bank digest changed');
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
for(let i=0;i<starts.entries.length;i++){
  const row=starts.entries[i], orig=periods.minimal[i];
  const M=BigInt(orig.period),a=BigInt(orig.start),Q=278460n*M;
  if(row.period!==orig.period || M%23n)throw Error('Period changed');
  const viable=[];
  for(let t=0;t<23;t++){
    const r=(a+BigInt(t)*(M/23n))%M, A=278460n*r+1n;
    if(gcd(A,Q)!==1n)continue;
    if(bank.some(w=>{const [x,d,f]=w.map(BigInt);return (A+f)%gcd(5n*x*d,Q)===0n}))continue;
    viable.push({t,start:String(r),initialPrimeResidue:String(A)});
  }
  if(viable.length!==row.validLifts || JSON.stringify(viable[0])!==JSON.stringify(row.first))throw Error('Prime-compatible witness changed');
}
console.log(JSON.stringify({periodCount:starts.entries.length,incidenceChecks:starts.entries.length*bank.length,
  validLifts:starts.entries.map(r=>r.validLifts),allGcdOne:true}));
