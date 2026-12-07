function choose(n, k) {
  let acc = 1n;
  for (let i = 1; i <= k; ++i) acc = acc * BigInt(n-i+1) / BigInt(i);
  return acc;
}
const q=8n**6n, R=10000n, keep=9976n;
const hc=Array.from({length:7},(_,i)=>choose(2*i,i)*8n**BigInt(6-i));
const square=Array(13).fill(0n);
for (let i=0;i<7;++i) for (let j=0;j<7;++j) square[i+j]+=hc[i]*hc[j];
const rem=Array.from({length:14},(_,i)=>(i===0?2n*q**2n:0n)-2n*(square[i]??0n)+(square[i-1]??0n));
if (rem.some(x=>x<0n) || rem.reduce((a,b)=>a+b)!==601106416n) throw Error('disk polynomial');
if (9978n**2n*2n*q*q>=10000n**2n*(2n*q*q-601106416n)) throw Error('uniform direction lower');
const matrix=Array.from({length:6},()=>Array(3).fill(0n));
function add(c,a,b,x,z){for(let i=0;i<=b;i++)for(let j=0;j<=z;j++)matrix[a+i][x+j]+=BigInt(c)*choose(b,i)*choose(z,j);}
add(30,0,5,0,2);add(15,0,5,1,1);for(let j=1;j<=5;j++)add(3,j,5-j,2,0);
add(-30,1,4,0,2);for(let j=1;j<=3;j++)add(-5,j,5-j,1,1);add(-15,0,5,2,0);
if (matrix.flat().some(x=>x<0n)) throw Error('finite-cell homogeneous coefficients');
let checked=0;
for(let V=1;V<=128;++V)for(let U=0;U<=V;++U){
  const v=BigInt(V),u=BigInt(U),n=v*v,m=n-u*u;
  const H=hc.reduce((s,c,i)=>s+c*m**BigInt(i)*n**BigInt(6-i),0n);
  const w=v*q*n**6n, x=R*u*H/w,y=R*v*H/w;
  if(x*x+y*y>2n*R*R || (x*u+y*v)**2n<2n*keep*keep*(u*u+v*v))throw Error('integer charge');
  checked++;
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function rat(a,b=1n){const g=gcd(a,b);return [a/g,b/g];}
function mul([a,b],[x,y]){return rat(a*x,b*y);}
function plus([a,b],[x,y]){return rat(a*y+x*b,b*y);}
function sub([a,b],[x,y]){return rat(a*y-x*b,b*y);}
function div([a,b],[x,y]){return rat(a*y,b*x);}
function pow([a,b],n){return rat(a**BigInt(n),b**BigInt(n));}
const A=8192n,J=2n**30n,k=10n,one=rat(1n),r=rat(A-1n,A);
const theta=div(mul(pow(r,2),sub(rat(16n,15n),rat(2n,2n**(2n*k)))),sub(one,pow(r,2)));
const signal=mul(mul(rat(2n*keep**2n*(J-(k+1n)*A)**2n),pow(r,12)),pow(sub(mul(rat(2n),theta),one),2));
const low=mul(pow(sub(one,pow(r,4)),4),signal);
const high=mul(rat(R**2n),mul(plus(mul(rat(8n*J),sub(one,pow(r,4))),rat(16n)),plus(mul(rat(J),sub(one,pow(r,12))),rat(2n))));
const [num,den]=div(low,high);
if(1000n*num<=1506n*den)throw Error('finite scalar');
console.log(JSON.stringify({rationalDirections:checked,degreeSixDirection:hc.map(String),finiteCellMatrix:matrix.map(row=>row.map(String)),afterFloors:String(keep),rankPriceFloorTrillionths:String(num*10n**12n/den),numerator:String(num),denominator:String(den)},null,2));
