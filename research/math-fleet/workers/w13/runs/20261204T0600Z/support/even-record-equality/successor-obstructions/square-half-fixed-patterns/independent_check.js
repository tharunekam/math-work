const W=360360;
function gcd(a,b){a=Math.abs(a);while(b){[a,b]=[b,a%b]}return a}
function tau(n){let t=0;for(let d=1;d*d<=n;d++)if(n%d===0)t+=d*d===n?1:2;return t}
function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
function assert(x){if(!x)throw Error('check failed')}
const J=[],tight=[];for(let j=1;j<=765;j++){let v=4*tau(gcd(W,j));if(v>j+2)J.push(j);if(v===j+2)tight.push(j)}
assert(JSON.stringify(J)==='[1,2,3,4,5,6,8,9,10,12,18,20,24]');assert(JSON.stringify(tight)==='[14,30]');
const fixed=[];
for(const [q,B,k] of [[3,10,1],[5,6,3]]){
 let count=0,wheel_count=0;
 for(let ell=17;ell<=10000;ell++)if(prime(ell)){
  const l=BigInt(ell),n=BigInt(q)*BigInt(B)**(l-1n)+2n*(l*l-1n),m=n-BigInt(k);
  assert(m%l===0n&&m>l*l);
  if(n%BigInt(W)===0n){wheel_count++;let ds=q===3?[1n,l]:[1n,3n,l];let packed=ds.concat(ds.map(d=>m/d));assert(new Set(packed).size===packed.length&&packed.length>k+2&&packed.every(d=>m%d===0n));}
  count++;
 }fixed.push([q,B,count,wheel_count]);
}
for(let a=1;a<5;a++)assert((a+2*a*a-2)%5!==0);
const free=[];
for(const ell of [17,37,73,107,163]){
 assert(prime(ell));const k=2*(ell*ell-1);if(k%9||gcd(k,5005)!==1)continue;
 const allowed=[],qs=[];let rejected=0;
 for(let a=1;a<ell;a++){
  let t=0;while((t*W-a+2)%ell!==0)t++;
  let pass=true;for(let j=1;j<=765;j++)if(2*tau(gcd(t*W-j,W*ell))>j+2){pass=false;break}
  assert(pass===J.every(j=>(a-2-j)%ell!==0));
  if(!pass){rejected++;continue}allowed.push(a);
  let base=1;for(let i=0;i<ell-1;i++)base=base*6%5005;
  let b=1;while((b*base+k)%5005!==0)b++;
  let q=b;while(q%ell!==a)q+=5005;while(q<=13||!prime(q))q+=5005*ell;
  const l=BigInt(ell),n=BigInt(q)*6n**(l-1n)+BigInt(k),M=W*ell;
  assert(q!==ell&&n%BigInt(W)===0n&&(n+2n-BigInt(q))%l===0n&&n>BigInt((24*ell)**2+24));
  for(let j=1;j<=765;j++)assert(2*tau(gcd(Number(n%BigInt(M))-j,M))<=j+2);
  qs.push([a,q]);
 }free.push([ell,allowed,rejected,qs]);
}
process.stdout.write(JSON.stringify({J,tight,fixed,free})+'\n');
