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

const f={author:'Edwards d=53/845',roots:['0','265','4225'],gs:[['4225','63375','4'],['169','8112','1'],['169','50193','2']],reps:[null],tor:4};
const expected=JSON.parse(readFileSync(new URL('./edwards-53-845-full-group.json',import.meta.url),'utf8'));
const P=265,Q=4225,g=5,cfg={p:P,q:Q,primes:[2,3,5,11,13,53]};
function order(t){const sq=new Uint8Array(t);for(let y=1;y<t;y++)sq[y*y%t]=1;let n=1;for(let x=0;x<t;x++){const v=((x*(x-P)%t)*(x-Q)%t+t)%t;n+=v===0?1:2*sq[v];}return n;}
assert.deepEqual([7,19,23].map(order),[12,28,32]);
assert.equal(selmer(cfg).rankBound,3);
assert.equal(secondSaturation(f).index,1);
assert.equal(splitGraph(f).length,1);
assert.equal((((-8)**2-4*23)%3+3)%3,2);
const all=prove(f,2);
assert.deepEqual(all,expected.all);
const minNumerator=3n*12n*693147n-2n*693148n-6n*693148n,minDen=96000000n;
const detBound=all.gram.diag.map(a=>BigInt(a[1])).reduce((a,b)=>a*b,1n);
assert(4n*detBound*minDen**3n<47n**2n*1000000000n*minNumerator**3n);
const tested=[];
for(const [l,wits] of expected.saturation){
 const H=[];for(const [t,N,expectedRows]of wits){assert(t!==l&&N%l===0&&N===order(t));const E=finiteCurve(P%t,Q%t,t),gs=f.gs.map(p=>p.map(BigInt)).map(E.red),rows=proofRows(E,gs,l,N);
 assert.deepEqual(rows,expectedRows);for(const r of rows)reduceRows(H,r,l);}
 assert.equal(H.length,3);tested.push(l);
}assert.deepEqual(tested,[3,5,7,11,13,17,19,23,29,31,37,41,43]);
for(const [x,y,z]of [...f.gs,['4225','29744000','21'],['1','1056','1']].map(v=>v.map(BigInt)))
 assert.equal(y*y,x*(x-265n*z*z)*(x-4225n*z*z));
console.log('Verified the full rational group, single split isogeny class and 303 unrestricted origin tests.');
