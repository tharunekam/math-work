import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass} from '../../five-mark-1-2-53/split-descent.mjs';
import {prove} from '../../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs';
const expected=JSON.parse(readFileSync(new URL('./certificates.json',import.meta.url),'utf8'));
function verifySat() {
  const left=29587,right=118336;
  const xs=[0,14,702],ys=[1,31863,11087335];
  const G=xs.map((x,i)=>[(12*x+4)*left,12*left*ys[i]]);
  const prime=n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>=2;};
  const mod=(a,p)=>(a%p+p)%p;
  function inv(a,p){let b=p,x=1,y=0;while(b){const k=Math.floor(a/b);[a,b]=[b,a-k*b];[x,y]=[y,x-k*y];}return mod(x,p);}
  function insert(basis,row,l) {
    let v=row.slice();
    for(const [i,t] of basis){const c=v[i];v=v.map((a,j)=>mod(a-c*t[j],l));}
    const i=v.findIndex(a=>a!==0);
    if(i<0)return false;
    const k=inv(v[i],l);basis.push([i,v.map(a=>a*k%l)]);return true;
  }
  const records=[];
  for(let l=3;l<=85;l+=2)if(prime(l))records.push({l,basis:[],witnesses:[]});
  const counts=[];
  for(let p=5;p<=20000&&records.some(o=>o.basis.length<3);p++) {
    if(!prime(p)||left*right%p===0||(right-left)%p===0)continue;
    const a=left%p,b=right%p,squares=new Uint8Array(p);
    for(let y=1;y<p;y++)squares[y*y%p]=1;
    let size=1;
    for(let x=0;x<p;x++){const t=mod((x*(x-a)%p)*(x-b),p);size+=t===0?1:2*squares[t];}
    if(counts.length<14)counts.push([p,size]);
    function add(P,Q){
      if(!P||!Q)return P||Q;
      const [x,y]=P,[v,w]=Q;let slope;
      if(x===v){if(mod(y+w,p)===0)return null;slope=mod(3*x*x-2*(a+b)*x+a*b,p)*inv(mod(2*y,p),p)%p;}
      else slope=mod(w-y,p)*inv(mod(v-x,p),p)%p;
      const X=mod(slope*slope+a+b-x-v,p);return [X,mod(slope*(x-X)-y,p)];
    }
    function mul(n,P){let Q=null;for(;n;n=Math.floor(n/2),P=add(P,P))if(n%2)Q=add(Q,P);return Q;}
    const gs=G.map(([x,y])=>[x%p,y%p]);
    for(const o of records) {
      const l=o.l;if(size%l||l===p||o.basis.length===3)continue;
      const image=gs.map(P=>mul(size/l,P)),first=image.find(Boolean);
      if(!first)continue;
      const table=new Map();let P=null;
      for(let i=0;i<l;i++,P=add(P,first))table.set(String(P),i);
      if(P||table.size!==l)throw Error('wrong finite order');
      const second=image.find(R=>!table.has(String(R))),X=[],Y=[];
      for(let R of image) {
        for(let j=0;j<l;j++){
          const x=table.get(String(R));
          if(x!==undefined){X.push(x);Y.push(j);break;}
          R=add(R,[second[0],mod(-second[1],p)]);
        }
      }
      if(X.length!==3)throw Error('incomplete finite row');
      const rows=second?[X,Y]:[X];
      let gain=false;for(const r of rows)if(insert(o.basis,r,l))gain=true;
      if(gain)o.witnesses.push([p,size,rows]);
    }
  }
  if(records.some(o=>o.basis.length!==3))throw Error('unsaturated direction');
  return {counts,witnesses:records.map(o=>[o.l,o.witnesses])};
}
function heightBits(){
  const p=29587n,q=118336n;
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  function twice([n,d]){
    const N=(n*n-p*q*d*d)**2n,D=4n*n*d*(n-p*d)*(n-q*d),g=gcd(N,D);
    return[N/g,D/g];
  }
  return [0n,14n,702n].map(x=>{
    let P=[(12n*x+4n)*p,1n];for(let i=0;i<4;i++)P=twice(P);
    return P[0].toString(2).length;
  });
}
const cases=[
  {p:1524,q:6084,primes:[2,3,5,13,19,127],rank:2,
   factors:[1524,39,38,40],private:[127,13,19,5]},
  {p:44535929872,q:53974440976,primes:[2,3,7,11,23,41,47,241,719],rank:1,
   factors:[574,482,135172,24,23,22],private:[7,241,47,3,23,11]},
  {p:29587,q:118336,primes:[2,3,19,43,173,29587],rank:3}
];
for(const c of cases) {
  assert.equal(selmer(c).rankBound,c.rank);
  for(const [i,p] of (c.private??[]).entries()){
    assert.equal(c.factors[i]%p,0);
    assert.notEqual(c.factors[i]%(p*p),0);
    assert(c.factors.every((v,j)=>i===j||v%p!==0));
  }
}
const field={roots:['0','29587','118336'],
 gs:[['118348','355044','1'],['5088964','11312766972','1'],['249359236','3936491767740','1']],
 reps:[null]};
const roots=field.roots.map(BigInt),labels=[-1n,...cases[2].primes.map(BigInt)];
let span=new Set([0]);
for(const x of [...roots.slice(0,2),...field.gs.map(v=>BigInt(v[0]))]){
  const mask=globalClass(x,1n,roots,labels);
  span=new Set([...span,...[...span].map(y=>y^mask)]);
}
assert.equal(span.size,32);
assert.deepEqual(heightBits(),[1515,1167,3352]);
const finite=verifySat();
assert.deepEqual(finite,expected.saturation);
assert.equal(finite.witnesses.length,22);
assert.equal(finite.witnesses.flatMap(v=>v[1]).length,66);
assert.deepEqual(finite.counts.slice(0,2),[[5,8],[7,12]]);
const all=prove(field,2);
assert.equal(all.lambda,'880');
assert.deepEqual(all.levels.map(v=>v.cap),[45,12]);
assert.deepEqual([all.words,all.pruned,all.translated,all.dest.length,all.origins.tests],[7813,7729,335,9,484767]);
assert.deepEqual(all.origins.accepted,expected.accepted);
for(const model of all.origins.accepted)for(const mark of model.marks){
  const x=BigInt(mark.x),y=BigInt(mark.y);
  assert.equal(model.abc.reduce((n,a)=>n*(1n+BigInt(a)*x),1n),y*y);
}
console.log('Verified three ranks, the complete lattice, all origins and four positive marks.');
