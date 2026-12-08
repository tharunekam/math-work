'use strict';
function regularArc(assert){
 function perHost(m){
  const phi=m===12?[1n,0n,-1n,0n,1n]:Array(m).fill(1n),d=phi.length-1,zero=Array(d).fill(0n),one=zero.map((_,i)=>BigInt(i===0));
  const add=(a,b)=>a.map((c,i)=>c+b[i]),sub=(a,b)=>a.map((c,i)=>c-b[i]),same=(a,b)=>a.every((c,i)=>c===b[i]),key=a=>a.join(',');
  function mul(a,b){const c=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]+=a[i]*b[j];for(let k=c.length-1;k>=d;k--)if(c[k]){for(let i=0;i<d;i++)c[k-d+i]-=c[k]*phi[i];}return c.slice(0,d);}
  const z=zero.map((_,i)=>BigInt(i===1)),U=[one];for(let i=1;i<m;i++)U.push(mul(U[i-1],z));assert(same(mul(U.at(-1),z),one));
  const two=add(one,one),conj=k=>(m-k)%m,old=Array.from({length:Math.floor(m/2)},(_,i)=>sub(sub(two,U[i+1]),U[m-1-i]));
  const pinLen=new Set();for(let i=0;i<11;i++)for(let j=0;j<i;j++)pinLen.add(key(sub(sub(two,U[i-j]),U[m-i+j])));
  assert.equal(pinLen.size,old.length);assert(old.every(x=>pinLen.has(key(x))));
  const counts={},external=new Map();let cases=0,circle=0,eligible=0;
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++){
   // Q_i-Q_j = X*(conj(z_j)-conj(z_i)) + Y*(z_j-z_i), where Y=conj X.
   const a=sub(U[conj(j)],U[conj(i)]),b=sub(U[j],U[i]),c=sub(U[conj(k)],U[conj(i)]),e=sub(U[k],U[i]),det=sub(mul(a,e),mul(b,c)),d2=mul(det,det);
   assert(!same(det,zero));const P=U.map(x=>mul(x,det)),sq=old.map(r=>mul(r,d2)),K=new Set(sq.map(key));
   for(let h=0;h<old.length;h++)for(let l=0;l<old.length;l++)for(let n=0;n<old.length;n++){
    cases++;const q=sub(old[h],old[l]),r=sub(old[h],old[n]),X=sub(mul(q,e),mul(b,r)),Y=sub(mul(a,r),mul(q,c));
    const spoke=i=>mul(sub(X,P[i]),sub(Y,P[conj(i)]));
    if(!same(spoke(i),sq[h]))continue;circle++;
    const host=P.findIndex(t=>same(t,X));if(host>=0&&host<11)continue;
    const palette=new Set(K);for(let b=0;b<11&&palette.size<=6;b++)palette.add(key(spoke(b)));if(palette.size>6)continue;
    eligible++;if(host<0&&!same(X,zero)){external.set(key(spoke(0))+'|'+key(spoke(1)),true);continue;}
    const id=host<0?'center':'vertex'+host;counts[id]=(counts[id]||0)+1;
   }
  }
  assert.equal(external.size,0);
  const centerPalette=old.some(x=>same(x,one))?old.length:old.length+1;
  const labels=[...Object.keys(counts)].sort(),complete=new Set(labels);if(centerPalette<=6)complete.add('center');
  const expected=m===11?['center']:m===12?['center','vertex11']:['vertex11','vertex12'];
  assert.deepEqual([...complete].sort(),expected);
  return {m,old:old.length,triples:cases,passMeasuredCircle:circle,qualifiedOrderedTriples:eligible,oldSpokeExtensions:counts,centerPalette,distinctOrderTwelveExtensions:[...complete].sort()};
 }
 return [11,12,13].map(perHost);
}
console.log(JSON.stringify(regularArc(require('node:assert/strict')),null,2));
