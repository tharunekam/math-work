const W=360360, Q=[17,19,31], M=W*17*19*31, P=2*M;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function pow(a,e,m){let r=1n,b=BigInt(a)%BigInt(m),n=BigInt(m);while(e){if(e%2)r=r*b%n;b=b*b%n;e=Math.floor(e/2)}return Number(r)}
const primes=[2,3,5,7,11,13,...Q];
function tau(x){let t=1;for(const p of primes){let e=0;while(x%p===0){x/=p;e++}t*=e+1}if(x!==1)throw Error('unexpected prime');return t}
const T=2*tau(M)-3;
// CRT enumerate endpoint multiples of W directly, independently of inverse formula.
const F=new Map();
for(let k=0;k<17*19*31;k++){
 const n=W*k, rs=Q.map(p=>n%p);let hit=null;
 for(let j=1;j<=T;j++){const d=gcd(Math.abs(n-j),M),lo=2*tau(d);if(lo>j+2){hit=[j,d,lo];break}}
 F.set(rs.join(','),hit)
}
const units=[];for(let a=1;a<W;a++)if(gcd(a,W)===1)units.push(a);
// Build exact structural CRT classes without using primary general predicates.
const qr11=[1,3,4,5,9], general={};
for(const q of [7,11]){let count=0;for(const a of units){if(a%4!==1||!qr11.includes(a%11))continue;
 if(q===7){if(a%5!==1||a%7!==1)continue; if(a%9===1){if(a%13===10)count++}else if(a%3===2&&[4,6,10].includes(a%13))count++}
 else {if(a%9!==1)continue; const p5=a%5,p7=a%7,p13=a%13;if([1,3].includes(p5)&&[1,6].includes(p7)&&[1,6].includes(p13)&&!(p5===1&&p7===1&&p13===1))count++}}
 general[q]=count}
function nmod(a,q,C,elev,m,exp){const B=elev?C*pow(a,exp+2,m):C*a;return (q*pow(B,exp,m)+2*pow(a,5,m)-2+m)%m}
const patterns=[];for(const [q,C,elev] of [[7,330,false],[7,110,true],[11,210,false],[11,390,false],[11,546,false]]){
 const wheel=units.filter(a=>[8,9,5,7,11,13].every(m=>nmod(a,q,C,elev,m,720+(a-1)%720)===0));
 let total=0,passed=0;const cells=new Set(),surv=new Set(),hist={},excluded=[];
 for(const a0 of wheel){let cnt=0;for(const a of [a0,a0+W]){const v=Q.map(p=>Array.from({length:p-1},(_,i)=>nmod(i+1,q,C,elev,p,720+(a-1)%720)));for(const x of v[0])for(const y of v[1])for(const z of v[2]){const k=[x,y,z].join(',');total++;cells.add(k);const f=F.get(k);if(f===null){passed++;cnt++;surv.add(k)}else{hist[f[0]]=(hist[f[0]]||0)+1}}}if(cnt===0)excluded.push(a0)}
 const exceptions=Q.filter(a=>[8,9,5,7,11,13].every(m=>nmod(a,q,C,elev,m,a-1)===0));
 patterns.push({q,C,elev,wheel:wheel.length,classes:total,pass:passed,cells:cells.size,surviving_cells:surv.size,excluded_wheel_classes:excluded,ell_exceptions:exceptions,hist,surviving_mod17:[...new Set([...surv].map(k=>+k.split(',')[0]))].sort((a,b)=>a-b)})
}
const mod9=[2,5,8].map(a=>[a,[1,2,4,5,7,8].filter(c=>(7*pow(c*a,4,9)+2*pow(a,5,9)-2)%9===0)]);
function canon(x){if(Array.isArray(x))return '['+x.map(canon).join(',')+']';if(x&&typeof x==='object')return '{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+':'+canon(x[k])).join(',')+'}';return JSON.stringify(x)}
console.log(canon({W,M,period:P,cutoff:T,general,mod9,patterns}));
