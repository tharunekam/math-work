// Exact integer replay; run with node cyclic-periodic-star-masses-replay.js.
function main(){
const assert=(v,msg)=>{if(!v)throw Error(msg)};
const fact=n=>{let v=1n;for(let i=2;i<=n;i++)v*=BigInt(i);return v};
const pow=(x,n)=>BigInt(x)**BigInt(n);
const gcd=(a,b)=>b?gcd(b,a%b):a;
function* comp(n,k,p=[]){if(k===1){yield [...p,n];return}for(let i=0;i<=n;i++)yield*comp(n-i,k-1,[...p,i])}
function positive(a){let s=0;for(let i=0;i<a.length;i++){s+=a[i]-1;if(s<=0)return false}return true}
function gain(x,m){let q=x.length,z=0n;for(let j=0;j<q;j++){let y=-BigInt(x[(j+m)%q]);for(let d=1;d<=m-2;d++)y+=BigInt(x[(j+d)%q]);z+=pow(x[j],m)*y}return z}
function profile(m,q){let g=gcd(m,q);if(g<=1)return null;let p=g%2===0?(m===4?[3,1]:[4,0]):[3,1,...Array(g-2).fill(2)];return Array.from({length:q},(_,i)=>p[i%p.length])}
function predicted(m,q){let g=gcd(m,q);if(g%2===0){if(m===4)return BigInt(q)*42n;return BigInt(q)*pow(4,m)*BigInt(m-4)}
return BigInt(q/g)*(pow(3,m)*BigInt(2*(m-4))+BigInt(2*m-5)+pow(2,m)*BigInt(2*(g-2)*(m-3)+1));}
let receipt={parameter_cases:0,canonical_patterns:0,weighted_window_evaluations:0,exact_polynomial_cases:0,concentrated_cases:0,rank_five_polynomial_cases:0};
for(let m=4;m<=40;m++)for(let q=m+1;q<=3*m;q++){let x=profile(m,q);if(!x)continue;assert(x.reduce((a,b)=>a+b,0)===2*q,"total");let a=gain(x,m);assert(a===predicted(m,q),"gain formula "+m+","+q);assert(a>BigInt(q*(m-3))*pow(2,m+1),"strict gain");receipt.parameter_cases++;
for(let h=2;h<=gcd(m,q);h++)if(m%h===0&&q%h===0&&m>2*h){let y=Array.from({length:q},(_,i)=>i%h?0:2*h);assert(gain(y,m)===BigInt(q)*pow(2,m+1)*pow(h,m-1)*BigInt(m-2*h),"concentrated");receipt.concentrated_cases++}
if(m>9)continue;
let z=0n;for(let a of comp(m+1,m)){if(!positive(a))continue;receipt.canonical_patterns++;let w=fact(m+1);for(let v of a)w/=fact(v);for(let j=0;j<q;j++){let t=w;for(let i=0;i<m;i++)t*=pow(x[(j+i)%q],a[i]);z+=t;receipt.weighted_window_evaluations++}}
assert(z===BigInt(q)*pow(m,m)*pow(2,m+1),"old polynomial flatness");receipt.exact_polynomial_cases++}
for(let b=1;b<=30;b++)for(let a=0;a<=b;a++){let x=Array.from({length:6},(_,i)=>b+(i%2?-a:a));let expected=6n*(pow(b,5)+2n*pow(b,3)*pow(a,2)-3n*BigInt(b)*pow(a,4));assert(gain(x,4)===expected,"rank 5 polynomial");receipt.rank_five_polynomial_cases++}
return receipt;}
console.log(JSON.stringify(main(),null,2));
