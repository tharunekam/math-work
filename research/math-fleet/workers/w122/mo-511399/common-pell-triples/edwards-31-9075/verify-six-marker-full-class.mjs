import assert from 'node:assert/strict';
import {selmer} from '../five-mark-1-2-53/split-descent.mjs';
import {prove} from '../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs';
import {secondSaturation,splitGraph} from '../../projective-grids/record-quotients/verify-record-isogeny-descent.mjs';
import { readFileSync } from 'node:fs';
import { model } from '../../projective-grids/record-quotients/verify-record-isogeny-descent.mjs';
function finiteCurve(p,q,t){
 const mod=x=>{x%=t;return x<0?x+t:x;},m=(x,y)=>mod(x*y),pow=(x,k)=>{let v=1;for(;k;k=Math.floor(k/2),x=m(x,x))if(k%2)v=m(v,x);return v;};
 function inv(a){let r=t,s=a,x=0,y=1;while(s){const q=Math.floor(r/s);[r,s]=[s,r-q*s];[x,y]=[y,x-q*y];}if(r!==1)throw Error('zero inverse');return mod(x);}
 const neg=P=>P&&[P[0],mod(-P[1])],key=P=>P?P[0]+','+P[1]:'O';
 function add(P,Q){if(!P||!Q)return P||Q;const [x,y]=P,[u,v]=Q;let s;if(x===u){if(mod(y+v)===0)return null;s=m(mod(3*m(x,x)-2*m(p+q,x)+m(p,q)),inv(mod(y+y)));}else s=m(mod(v-y),inv(mod(u-x)));
  const z=mod(m(s,s)+p+q-x-u);return[z,mod(m(s,mod(x-z))-y)];}
 const mul=(k,P)=>{if(k<0){P=neg(P);k=-k;}let Q=null;for(;k;k=Math.floor(k/2),P=add(P,P))if(k%2)Q=add(Q,P);return Q;};
 const red=G=>{const [X,Y,Z]=G.map(x=>Number((x%BigInt(t)+BigInt(t))%BigInt(t)));if(!Z)return null;const u=inv(Z);return [m(X,m(u,u)),m(Y,m(u,m(u,u)))];};
 return {m,add,neg,mul,key,red};
}
function reduceRows(basis,row,l){const m=x=>(x%l+l)%l;let r=row.slice();for(const [p,s]of basis){const a=r[p];if(a)r=r.map((v,j)=>m(v-a*s[j]));}
 let j=r.findIndex(x=>x);if(j<0)return false;let inv=1;while(m(inv*r[j])!==1)inv++;r=r.map(x=>m(x*inv));basis.push([j,r]);return true;
}
function proofRows(E,gens,l,N){const D=gens.map(P=>E.mul(N/l,P)),a=D.find(Boolean);if(!a)return [];const tab=new Map();let P=null;for(let j=0;j<l;j++,P=E.add(P,a))tab.set(E.key(P),j);
 if(P||tab.size!==l)throw Error('wrong group order');const b=D.find(p=>!tab.has(E.key(p))),x=[],y=[];for(const g of D){let h=g;
  for(let j=0;j<l;j++){const a=tab.get(E.key(h));if(a!==undefined){x.push(a);y.push(j);break;}h=E.add(h,E.neg(b));}
 }if(x.length!==3)throw Error('torsion coordinates');return b?[x,y]:[x];
}


const P=93,Q=27225;
function order(t){const sq=new Uint8Array(t);for(let y=1;y<t;y++)sq[y*y%t]=1;let n=1;for(let x=0;x<t;x++){const v=((x*(x-P)%t)*(x-Q)%t+t)%t;n+=v===0?1:2*sq[v];}return n;}
function primesTo(n){let p=[];for(let i=2;i<=n;i++)if(p.every(k=>k*k>i||i%k))p.push(i);return p;}

const expected=JSON.parse(readFileSync(new URL('./six-marker-full-class.json',import.meta.url),'utf8'));
const field=expected.field;
assert.deepEqual(field.roots,['0','93','27225']);
assert.equal(selmer({p:P,q:Q,primes:[2,3,5,7,11,17,19,31]}).rankBound,3);
assert.equal(secondSaturation(field).index,1);
assert.equal(splitGraph(field).length,1);
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
let tor=0;
for(const [t,n] of expected.reductions){assert.equal(n,order(t));tor=gcd(tor,n);}
assert.equal(tor,4);
const [t,n,trace]=expected.frob;
assert.equal(order(t),n);assert.equal(trace,t+1-n);assert.equal(((trace*trace-4*t)%3+3)%3,2);
const M=model(field.roots);
const gs=field.gs.map(row=>row.map(BigInt)),tors=[null,...field.roots.map(x=>[BigInt(x),0n,1n])];
assert.deepEqual(expected.marks.map(v=>v[0]),[18,20,26,33,55,120]);
for(const [k,row,[v,j]] of expected.marks){
  const [x,y,z]=row.map(BigInt);
  assert.equal(x*BigInt(k)**2n,27225n*z*z);
  assert.equal(y*y,x*(x-93n*z*z)*(x-27225n*z*z));
  let point=tors[j];
  for(const [i,power] of v.entries()){
    const [X,Y,Z]=gs[i];
    for(let h=0;h<Math.abs(power);h++)point=M.add(point,[X,power>0?Y:-Y,Z]);
  }
  assert.deepEqual(point,[x,y,z]);
}
const A=-93n,B=27132n;
let live=[[false,0n],[true,0n]],q=1n;
for(let exponent=1;exponent<=5;exponent++){
  const next=[];
  for(const [rev,r] of live)for(const x of [r,r+q]){
    if(rev&&x%2n)continue;
    const [n,d]=rev?[1n,x]:[x,1n];
    const U=(n*n-A*B*d*d)**2n,V=4n*n*d*(n-A*d)*(n-B*d);
    if(U%(2n*q)===0n&&V%(2n*q)===0n)next.push([rev,x]);
  }
  q*=2n;live=next;
}
assert.equal(live.length,0);
const all=prove(field,2);
assert.deepEqual(all,expected.all);
assert(all.gram.lower==='772');
const diag=all.gram.diag.map(a=>BigInt(a[1]));
assert(4n*diag.reduce((a,b)=>a*b,1n)*64n < 64n**2n * 1000000000n);
assert.deepEqual(expected.saturation.map(v=>v[0]),primesTo(63).filter(p=>p>2));
for(const [l,witnesses] of expected.saturation){const basis=[];
  for(const [prime,size,recorded] of witnesses){
    assert(primesTo(prime).includes(prime));assert.notEqual(prime,l);assert.equal(size%l,0);assert.equal(size,order(prime));
    assert(![2,3,5,7,11,17,19,31].includes(prime));
    const E=finiteCurve(P%prime,Q%prime,prime),rows=proofRows(E,gs.map(E.red),l,size);
    assert.deepEqual(rows,recorded);
    for(const r of rows)reduceRows(basis,r,l);
  }
  assert.equal(basis.length,3);
}
assert.deepEqual(all.dest,[]);
assert.deepEqual(all.origins,{tests:0,accepted:[]});
console.log('Verified six source marks, a full rank-three basis and zero positive inputs on the complete split class.');
