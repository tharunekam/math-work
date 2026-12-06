import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer} from '../five-mark-1-2-53/split-descent.mjs';
import {prove} from '../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs';
import {secondSaturation,splitGraph} from '../../projective-grids/record-quotients/verify-record-isogeny-descent.mjs';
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


const f={"author":"Arithmetic quotient of (1,41,165)","roots":["0","1650","1681"],"gs":[["1025","-20500","1"],["205","20910","1"],["410","25420","1"]],"reps":[null],"tor":4};
const expected=JSON.parse(readFileSync(new URL('./complete-1-41-165.json',import.meta.url),'utf8'));
const P=1650,Q=1681,primes=[2,3,5,11,31,41];
function order(t){
 const squares=new Uint8Array(t);
 for(let y=0;y<t;y++)squares[y*y%t]++;
 let n=1;
 for(let x=0;x<t;x++)n+=squares[((x*(x-P)%t)*(x-Q)%t+t)%t];
 return n;
}
assert.deepEqual([7,13,23].map(order),[12,16,32]);
assert.equal(((-8)**2-4*23+30)%3,2);
assert.equal(selmer({p:P,q:Q,primes}).rankBound,3);
assert.equal(secondSaturation(f).index,1);
assert.equal(splitGraph(f).length,1);
const all=prove(f,2);
assert.deepEqual(all,expected.all);
const D=all.gram.diag.map(v=>BigInt(v[1])).reduce((a,b)=>a*b,1n);
assert(4n*D<63n**2n*110n**3n);
const tests=[];
for(const [l,places]of expected.saturation){
 const basis=[];
 for(const [t,n,expectedRows]of places){
  assert(t!==l&&n%l===0&&n===order(t));const E=finiteCurve(P%t,Q%t,t);
  const rows=proofRows(E,f.gs.map(z=>E.red(z.map(BigInt))),l,n);
  assert.deepEqual(rows,expectedRows);
  for(const r of rows)reduceRows(basis,r,l);
 }
 assert.equal(basis.length,3);tests.push(l);
}
assert.deepEqual(tests,[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]);
assert.deepEqual(all.origins.accepted.map(a=>[a.abc,a.marks.map(z=>Number(z.x)).sort((a,b)=>a-b)]),[[['1','41','165'],[3,7,999,5928]]]);
console.log('Verified the complete group, split vertex and four paths for the (1,41,165) class.');
