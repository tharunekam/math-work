function strictGuards(modulus,shifts,divisors){const M=BigInt(modulus),U=[...new Set(shifts.flatMap(d=>divisors.map(p=>String(BigInt(d)+BigInt(p)))))].map(BigInt),size=U.length;let left=U.slice(),guards=[],product=1n;const isprime=q=>{if(q<2)return false;for(let d=2;d*d<=q;d++)if(q%d===0)return false;return true};
for(let q=41;left.length;q+=20){if(!Number.isSafeInteger(q*q))throw Error("prime search exceeded exact Number range");if(M%BigInt(q)===0n||!isprime(q))continue;let used=new Uint8Array(q),a=0,b=1;for(let i=0;i<q-1;i++){used[a]=1;[a,b]=[b,(a+b)%q]}let card=used.reduce((x,y)=>x+y,0);if(a!==0||b!==1||4*card>3*(q-1))throw Error("Fibonacci orbit bound");let freq=new Uint32Array(q);for(let z of left){let t=Number(z%BigInt(q));if(t<0)t+=q;freq[t]++}let best=left.length+1,rr=0;for(let r=0;r<q;r++){let n=0;for(let t=0;t<q;t++)if(used[(r+q-t)%q])n+=freq[t];if(n<best){rr=r;best=n}}
let before=left.length;left=left.filter(z=>{let t=Number(z%BigInt(q));return used[(rr+2*q-t)%q]===1});if(left.length!==best||4*best>3*before)throw Error("guard bound");guards.push({q,residue:rr,distinct_fib_residues:card,before,after:best});product*=BigInt(q)}
return {distinct_offsets:size,guards,extra_modulus:String(product),extra_bits:product.toString(2).length,unresolved:0}}
import {readFileSync} from 'node:fs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const cs=read('../four-shifts/certificates.json')[1],rc=read('../four-shifts/receipts.json')[1];
console.log(JSON.stringify(strictGuards(rc.crtModulus,cs.shifts,cs.residues.map(q=>q[0])),null,2));
