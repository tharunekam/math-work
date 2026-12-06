import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function coefficients(h) {
  const m = h*h, k = (m-1n)/2n, n = Number((h+1n)/2n);
  const c = Array(Number(h)+1).fill(0n);
  const a = [k-h, -2n*h, -k-h];
  for (let i=0;i<3;i++) for (let j=0;j<3;j++) {
    const r=n-i, s=n-1-j;
    for (let q=Math.abs(r-s);q<=r+s;q+=2) c[q]+=2n*a[i]*a[j];
  }
  c[0]+=2n*(m-k*k);
  c[1]+=m-3n*k*k;
  if(c[0]!==10n*m-2n*k*k || c.some(x=>x< -20n*k*k||x>20n*k*k)) throw Error('coefficient bounds');
  return c;
}
function checkParameter(h,N,c) {
  const m=h*h,k=(m-1n)/2n,g=2n*h*k,n=Number((h+1n)/2n);
  const A=(N+1n)/(2n*k*k),B=(N-1n)/(2n*m);
  if(2n*k*k*A!==N+1n||2n*m*B!==N-1n||A<=0n||B<=A)throw Error('admissibility');
  let p=1n,z=N-h*(N+1n)/k;
  for(let j=2;j<=n;j++) [p,z]=[z,2n*N*z-p];
  const top=(m-k*k)*(N+1n)+2n*k*k*p*z;
  if(top%(2n*m*k*k))throw Error('nonintegral C');
  const C=top/(2n*m*k*k),W=2n*C-A-B;
  let u0=1n,u1=2n*N,t0=1n,t1=N,sum=0n,L=0n;
  for(const q of c){
    sum+=q*u0;L+=q*t1;
    [u0,u1]=[u1,2n*N*u1-u0];[t0,t1]=[t1,2n*N*t1-t0];
  }
  if(sum!==4n*m*k*k*W)throw Error('Chebyshev expansion');
  const K=8n*m*g*k*k, dy=K*K*A*B*(C-A)*(C-B);
  if(!(L*L<dy&&dy<(L+1n)**2n))throw Error('exact square gap');
}
function runChecks(inputs) {
  const groups=[];
  for(let h=5;h<=51;h+=2){
    const H=BigInt(h), m=H*H,k=(m-1n)/2n,c=coefficients(H);
    const test=inputs.cases.filter(v=>v.m===Number(m));
    for(const it of test){
      const t=BigInt(it.T),A=(t*t-1n)/m;
      checkParameter(H,2n*k*k*A-1n,c);
    }
    groups.push({h,count:test.length,c0:String(c[0]),cmax:String(c.reduce((s,x)=>s>(x<0n?-x:x)?s:(x<0n?-x:x),0n)),leftGenus:2*h-1,rightGenus:2*h-3,threeLineGenus:6*h-1});
  }
  for(let h=53;h<=501;h+=2)coefficients(BigInt(h));
  return {total:groups.reduce((s,v)=>s+v.count,0),coefficientOrdersThrough:501,groups};
}
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
const result=runChecks(read('./split-isogeny-census.json'));
assert.deepEqual(result,read('./chebyshev-neighbor-gaps.json'));
console.log(result.total+' strict square gaps and coefficients through h=501 verified.');
