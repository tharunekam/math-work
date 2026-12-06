// Run: node three-exception-eleven.mjs
import {readFileSync} from 'node:fs';
function factor(n,limit=2000000){
 const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a},pow=(a,n,p)=>{let r=1n;for(;n;a=a*a%p,n>>=1n)if(n&1n)r=r*a%p;return r};
 function pr(a){if(a<2n)return false;for(const b of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n]){if(a%b===0n)return a===b;let t=a-1n;while(!(t&1n))t>>=1n;let z=pow(b,t,a);if(z===1n||z===a-1n)continue;while(t<a-1n&&z!==a-1n){z=z*z%a;t*=2n}if(z!==a-1n)return false}return true}
 function split(n){if(pr(n))return [n];for(let p=2n;p<10000n;p++)if(n%p===0n)return [...split(p),...split(n/p)];for(let c=1n;c<=5n;c++){let y=2n,g=1n,x=0n,k=1,count=0;while(g===1n&&count<limit){x=y;for(let i=0;i<k;i++)y=(y*y+c)%n;for(let i=0;i<k;i+=64){let a=1n;for(let j=i;j<Math.min(i+64,k);j++){y=(y*y+c)%n;a=a*(x-y)%n}g=gcd(a,n);if(g!==1n)break}k*=2;count+=k}if(g>1n&&g<n)return [...split(g),...split(n/g)]}return ['?'+n]}
 return split(BigInt(n)).map(String);
}
function q11Reprice(stock,center){
 const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a},pow=(a,n,p)=>{let z=1n;for(;n;a=a*a%p,n>>=1n)if(n&1n)z=z*a%p;return z};
 const S=BigInt(stock.scale),F=[0n,1n];for(let i=2;i<=1453;i++)F.push(F[i-1]+F[i-2]);const G=n=>gcd(F[n],F[n+1]-1n);
 const known={242:['97420733208491869044199'],484:['97415813466381445596089'],726:['9439','2435731','363397849','1135879408779734256195614761'],1452:['9490559604335963796081847699035385001836615801']};
 const certificates=new Map([['2',{p:'2'}]]);
 function prove(p){if(certificates.has(String(p)))return;const fs=factor(p-1n);if(fs.some(x=>x.startsWith('?'))||fs.reduce((x,y)=>x*BigInt(y),1n)!==p-1n)throw Error('incomplete predecessor');
 const distinct=[...new Set(fs)];const witnesses=distinct.map(s=>{const v=BigInt(s);prove(v);for(let b=2n;b<p;b++)if(pow(b,p-1n,p)===1n&&gcd(pow(b,(p-1n)/v,p)-1n,p)===1n)return String(b);throw Error('uncertified characteristic')});certificates.set(String(p),{p:String(p),factors:fs,witnesses})}
 const rows=[];for(const [t,arr] of Object.entries(known)){const T=Number(t);let R=G(T);for(const v of [2,3,11])if(T%v===0)for(let h;(h=gcd(R,G(T/v)))>1n;)R/=h;
 if(arr.reduce((z,p)=>z*BigInt(p),1n)!==R)throw Error('incomplete primitive factorization');
 for(const v of arr){const p=BigInt(v);prove(p);if(G(T)%p||[2,3,11].some(j=>!(T%j)&&!(G(T/j)%p)))throw Error('not primitive');
 const FF=F.slice(0,1452).map(x=>x%p),pk=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++){
 const ct=new Map;let m=0;const xs=Array.from({length:121},(_,i)=>FF[(2*h+12*i)%T]),ys=Array.from({length:121},(_,j)=>FF[(2*g+12*j)%T]**2n%p);
 for(const x of xs)for(const y of ys){const v=(x+y)%p,n=(ct.get(v)??0)+1;ct.set(v,n);if(n>m)m=n}pk.push(m)}
 rows.push({period:T,p:v,max:Math.max(...pk),by_phase:pk})}}
 const eleven=stock.other_finite.find(z=>z.q===11),j2=BigInt(eleven.layers.find(x=>x.j===2).upper),cheap=14n,den=121n,tail=(S+499n)/500n;
 const peaks=rows.reduce((x,y)=>x+y.max,0),lower=S-BigInt(eleven.upper)+j2-(BigInt(peaks)*S+14640n)/14641n-tail,coarse=S-BigInt(eleven.upper)+j2-(cheap*S+den-1n)/den-tail;
 const cr=center.find(x=>x.q===11),high=cr.exceptional_fields.filter(x=>Math.max(...x.peaks)>12);if(high.length!==1||high[0].p!=='23'||G(48)%23n)throw Error('wrong centered exceptions');
 if(36n*S>=121n*coarse||coarse>lower)throw Error('three-row test');
 return {exact_period_factors:known,certificates:[...certificates.values()],maxima:rows,combined_exact_peaks:peaks,scale:String(S),uniform_survivor_coarse:String(coarse),uniform_survivor_exact:String(lower),previous_layer_charge:String(j2),extra_high_tail:String(tail),three_fiber_numerator:36,three_fiber_denominator:121,centered_over_12:high.map(x=>x.p),period_48_prime_23:true}
}
const inputs=['doubled-prime-power-towers.json','three-exception-centered-traces.json'].map(x=>JSON.parse(readFileSync(x,'utf8')));
console.log(JSON.stringify(q11Reprice(...inputs),null,2));
