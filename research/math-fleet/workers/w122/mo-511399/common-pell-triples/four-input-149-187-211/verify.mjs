import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span,squareRoot} from '../five-mark-1-2-53/split-descent.mjs';
import {prove} from '../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs';

function verifySat(c) {
  const left=c.p,right=c.q;
  const G=c.field.gs.map(([x,y])=>[Number(x),Number(y)]);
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
  for(let l=3;l<=c.index;l+=2)if(prime(l))records.push({l,basis:[],witnesses:[]});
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


function heightBits(c){
  const p=BigInt(c.p),q=BigInt(c.q);
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  function twice([n,d]){
    const N=(n*n-p*q*d*d)**2n,D=4n*n*d*(n-p*d)*(n-q*d),g=gcd(N,D);
    return[N/g,D/g];
  }
  return c.field.gs.map(row=>BigInt(row[0])).map(x=>{
    let P=[x,1n];for(let i=0;i<4;i++)P=twice(P);
    return P[0].toString(2).length;
  });
}

function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function models(all){
 return all.origins.accepted.flatMap(m=>m.marks.map(h=>[...m.abc,h.x,h.y].join('/'))).sort();
}
function separateOriginCheck(c){
 const p=BigInt(c.p),q=BigInt(c.q),hits=[];
 for(const {z} of c.all.dest){
  const [n,d]=z.map(BigInt);
  for(let j=2n;j*q*d<n;j++){
   const b=j*(n-p*d),B=n-p*d*j,cc=j*(n-q*d),C=n-q*d*j;
   if(b%B||cc%C)continue;
   const y=squareRoot(j*(b/B)*(cc/C));if(y*y!==j*(b/B)*(cc/C))continue;
   const x=gcd(gcd(j-1n,b/B-1n),cc/C-1n);
   hits.push([(j-1n)/x,(b/B-1n)/x,(cc/C-1n)/x,x,y].join('/'));
  }
 }
 return hits.sort();
}
for(const num of [149,187,211,1199]){
 const c=JSON.parse(readFileSync(new URL('./class-'+num+'.json',import.meta.url),'utf8'));
 const roots=c.field.roots.map(BigInt),labels=[-1n,...c.primes.map(BigInt)];
 assert.equal(selmer(c).rankBound,3);
 const classes=[0n,roots[1],...c.field.gs.map(g=>BigInt(g[0]))].map(n=>globalClass(n,1n,roots,labels));
 assert.equal(span(classes).size,32);
 assert.deepEqual(heightBits(c),c.bits);
 c.bits.forEach((b,i)=>assert(b*0.693148/512<c.upper[i]));
 const d=c.minDen;
 // Since (6/pi)^2<4, the packing bound gives the displayed integer index cap.
 assert(Math.sqrt(4*c.upper.reduce((a,b)=>a*b,1)*d**3)<c.index+1);
 const r2=[149,1199].includes(num)?6:4;
 const oddCost=num===1199?2*Math.log(3)/3:0;
 assert(0.5*Math.log(c.q)-r2*Math.log(2)/6-oddCost-Math.log(c.q/(c.q-c.p))/3>16/d);
 assert.deepEqual(verifySat(c),c.finite);
 assert.equal(c.finite.counts.map(r=>r[1]).reduce(gcd),4);
 const order=c.finite.counts.find(row=>row[0]===c.frob)[1],trace=c.frob+1-order;
 assert.equal(((trace**2-4*c.frob)%3+3)%3,2);
 for(const v of [BigInt(c.p*c.q),BigInt(c.q*(c.q-c.p))])assert(squareRoot(v)**2n!==v);
 const result=prove(c.field,2);
 assert.deepEqual(result,c.all);
 assert.deepEqual(separateOriginCheck(c),models(result));
 console.log(num,'verified',result.dest.length,'destinations',result.origins.tests,'origins',models(result).length,'marks');
}
