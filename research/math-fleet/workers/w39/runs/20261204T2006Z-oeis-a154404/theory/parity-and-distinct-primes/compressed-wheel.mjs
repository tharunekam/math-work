function positiveWheelCounts(w,receipt){
function gcd(a,b){if(a<0n)a=-a;while(b){const r=a%b;a=b;b=r}return a}
function fibPair(n,m){if(!n)return [0n,1n%m];let [a,b]=fibPair(Math.floor(n/2),m);const x=(a*((2n*b-a+m)%m))%m,y=(a*a+b*b)%m;return n%2?[y,(x+y)%m]:[x,y]}
const indexPeriod=Number(receipt.common_period),coarse=w.base.period, rows=[0,132],M=BigInt(receipt.modulus_decimal),R=BigInt(receipt.target_decimal);
const coordinates=[{k:1,modulus:"2",residue:String(w.base.parity)},...w.base.residues.map(([m,r])=>({k:1,modulus:m,residue:r})),...w.rules];const groups=new Map();
for(const rule of coordinates){if(!groups.has(rule.k))groups.set(rule.k,[]);groups.get(rule.k).push(rule)}
const masks=[];for(const [k,group] of groups){const period=coarse*k;if(indexPeriod%period)throw Error("bad period");const masksHere=rows.map(()=>new Uint8Array(period).fill(1));group.sort((x,y)=>BigInt(x.modulus)<BigInt(y.modulus)?-1:1);
for(const rule of group){const m=BigInt(rule.modulus),r=BigInt(rule.residue);if(M%m||R%m!==r)throw Error("wrong coordinate");let a=0n,b=1n;for(let i=0;i<period;i++){for(let h=0;h<rows.length;h++){if(masksHere[h][i]&&gcd(r-a-BigInt(rows[h]),m)!==1n)masksHere[h][i]=0;}[a,b]=[b,(a+b)%m]}if(a!==0n||b!==1n)throw Error("bad return");}masks.push({period,rows:masksHere})}
const counts=rows.map((d,h)=>{let count=0,min=null;for(let s=0;s<indexPeriod;s++){const unit=masks.every(m=>m.rows[h][s%m.period]===1);if(unit){count++;if(min===null&&s>=2)min=s}if(s<45||s%1753===0){const independently=gcd(R-fibPair(s,M)[0]-BigInt(d),M)===1n;if(unit!==independently)throw Error("direct whole-CRT mismatch")}}return {shift:d,unitCells:count,firstEligibleIndex:min}});
const P=1000000,sieve=new Uint8Array(P+1),known=[];let remaining=M,num=1n,den=1n;for(let p=2;p<=P;p++){if(sieve[p])continue;for(let j=p*p;j<=P;j+=p)sieve[j]=1;const v=BigInt(p);if(remaining%v===0n){known.push(p);do{remaining/=v}while(remaining%v===0n);num*=v;den*=v-1n}}
let maxLarge=0,pow=1n;while(pow*BigInt(P+1)<=remaining){pow*=BigInt(P+1);maxLarge++}let common=gcd(num,den);num/=common;den/=common;
const ratioApprox=Number(num)/Number(den),ratioUpperApprox=ratioApprox*((P+1)/P)**maxLarge,unit=counts[0].unitCells/indexPeriod,L=Math.log((1+Math.sqrt(5))/2)*Math.log(4);return {period:indexPeriod,countedCoordinates:coordinates.length,counts,totientBound:{cutoff:P,knownPrimeDivisors:known,ratioLowerNumerator:String(num),ratioLowerDenominator:String(den),extraPrimeCountUpper:maxLarge,ratioUpperFactor:"((1000001)/1000000)^extraPrimeCountUpper",ratioLowerApprox:ratioApprox,ratioUpperApprox},approximateLeadingCoefficientInterval:[ratioApprox*unit/L,ratioUpperApprox*unit/L]}}

import { readFileSync } from 'node:fs';
const root = new URL('../joint-row-covers/five-shifts/factored/', import.meta.url);
const read = name => JSON.parse(readFileSync(new URL(name, root), 'utf8'));
console.log(JSON.stringify(positiveWheelCounts(read('positive.json'),read('positive-receipt.json')),null,2));
