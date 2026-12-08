// Run the exact fraction-free Gram solver on each target word, or independently verify a saved signed corpus.
import {readFileSync} from 'node:fs';
function gramProof(word,degree=3) {
  const prv=word.split("").map(Number),n=(1+Math.sqrt(1+8*word.length))/2,k=Math.max(...prv)+1,primes=[2,3,5,7,11].slice(0,k);
  function add(p,q,sg=1){let a=new Map(p);for(const [k,v] of q){const h=(a.get(k)||0)+sg*v;if(h)a.set(k,h);else a.delete(k);}return a;}
  function mul(p,q){let a=new Map();for(let [i,u] of p)for(let [j,v] of q){const h=(a.get(i*j)||0)+u*v;if(h)a.set(i*j,h);else a.delete(i*j);}return a;}
  const one=new Map([[1,1]]);
  const x=primes.map(p=>new Map([[p,1]]));
  function ds(i,j){if(i===j)return new Map();if(i>j)[i,j]=[j,i];return x[prv[i*(2*n-1-i)/2+j-i-1]];}
  function entry(o,i,j){return add(add(ds(o,i),ds(o,j)),ds(i,j),-1);}
  function minor(o,rs,cs){const a=rs.map(i=>cs.map(j=>entry(o,i,j)));const det=(i,j,k,l)=>add(mul(a[1][i],a[2][j]),mul(a[1][k],a[2][l]),-1);return add(add(mul(a[0][0],det(1,2,2,1)),mul(a[0][1],det(0,2,2,0)),-1),mul(a[0][2],det(0,1,1,0)));}
  function combos(arr,k){if(k===0)return [[]];return arr.flatMap((x,i)=>combos(arr.slice(i+1),k-1).map(t=>[x,...t]));}
  function multiset(arr,k){if(k===0)return [[]];return arr.flatMap((x,i)=>multiset(arr.slice(i),k-1).map(t=>[x,...t]));}
  const monos=multiset(primes,degree).map(t=>t.reduce((a,b)=>a*b,1)).sort((a,b)=>a-b);
  const shifts=multiset(primes,degree-3).map(t=>t.reduce((a,b)=>a*b,1));
  const gs=[];for(let o=0;o<1;o++){const triples=combos(Array.from({length:n},(_,i)=>i).filter(v=>o!==v),3);
    for(let i=0;i<triples.length;i++)for(let j=i;j<triples.length;j++){const a=triples[i],b=triples[j],p=minor(o,a,b);
      const pack=[o,...a,...b].reduceRight((a,b)=>a*16+b,0);
      for(const shift of shifts)gs.push({pack,shift,p:mul(p,new Map([[shift,1]]))});}}
  const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b!==0n)[a,b]=[b,a%b];return a;};
  const basis=new Map(),nm=monos.length,nt=nm+1,last=2*nm,chosen=[];
  function vec(p,j){const row=[...monos.map(m=>BigInt(p.get(m)||0)),...Array(nt).fill(0n)];row[nm+j]=1n;return row;}
  function cancel(row,pivot,base){const r=row[pivot],l=base[pivot],d=gcd(l,r),a=l/d,b=r/d;
    let g=0n;for(let j=pivot;j<row.length;j++){row[j]=a*row[j]-b*base[j];if(g!==1n)g=gcd(g,row[j]);}
    if(g>1n)for(let j=pivot;j<row.length;j++)row[j]/=g;
  }
  function reduce(row,make){for(let j=0;j<nm;j++){if(row[j]===0n)continue;if(basis.has(j))cancel(row,j,basis.get(j));else{if(make){basis.set(j,row);chosen.push(make-1);}return false;}}return true;}
  for(let j=0;j<gs.length&&chosen.length<nm;j++)reduce(vec(gs[j].p,chosen.length),j+1);
  const facs=[];for(let i=0;i<k;i++)facs.push({ij:[i,0],p:x[i]});for(let i=0;i<k;i++)for(let j=0;j<i;j++)facs.push({ij:[i,j+1],p:add(x[i],x[j],-1)});
  let best=null;
  for(const fs of multiset(facs,degree)){const poly=fs.reduce((p,a)=>mul(p,a.p),one);const v=vec(poly,nm);if(!reduce(v,false))continue;
    if(v[last]<0n)for(let j=nm;j<v.length;j++)v[j]=-v[j];
    const terms=[];for(let i=0;i<chosen.length;i++)if(v[nm+i])terms.push([gs[chosen[i]].pack,gs[chosen[i]].shift,(-v[nm+i]).toString()]);
    const score=terms.length*1000+terms.reduce((s,r)=>s+r[2].length,0);
    return {word,degree,rank:basis.size,scale:v[last].toString(),factors:fs.map(z=>z.ij),terms};
  }
  return best;
}
function validateCubicCertificate(cert) {
  const poly=(terms=[])=>new Map(terms), primes=[2,3,5,7,11];
  const n=(1+Math.sqrt(1+8*cert.word.length))/2,k=1+Math.max(...[...cert.word].map(Number));
  function plus(a,b){const p=new Map(a);for(const [idx,q] of b){const z=(p.get(idx)||0n)+q;if(z)p.set(idx,z);else p.delete(idx);}return p;}
  function scale(p,q){return new Map([...p].map(([idx,c])=>[idx,c*q]));}
  function prod(a,b){let p=poly();for(const [i,x] of a)for(const [j,y] of b){const v=(p.get(i+j)||0n)+x*y;if(v)p.set(i+j,v);else p.delete(i+j);}return p;}
  const one=poly([[0,1n]]);const vars=Array.from({length:k},(_,j)=>poly([[16**j,1n]]));
  if(BigInt(cert.scale)===0n||cert.factors.some(([a,b])=>a>=k||b>k||b===a+1))throw Error("invalid factors");
  let L=scale(one,BigInt(cert.scale));for(const [a,b] of cert.factors)L=prod(L,b?plus(vars[a],scale(vars[b-1],-1n)):vars[a]);
  const raw=(a,b)=>{if(a===b)return poly();if(a>b)[a,b]=[b,a];return vars[+cert.word[a*(2*n-1-a)/2+b-a-1]];};
  const detPerms=[[0,1,2,1],[1,2,0,1],[2,0,1,1],[2,1,0,-1],[0,2,1,-1],[1,0,2,-1]];
  let R=poly();for(let [bits,m,c] of cert.terms){
    const ids=Array.from({length:7},()=>{const v=bits%16;bits=Math.floor(bits/16);return v;});
    if(ids.some(i=>i>=n))throw Error("minor outside chart");
    const [o,r1,r2,r3,c1,c2,c3]=ids;
    const A=[r1,r2,r3].map(r=>[c1,c2,c3].map(col=>plus(plus(raw(o,r),raw(o,col)),scale(raw(r,col),-1n))));
    let det=poly();for(const [i,j,k,sign] of detPerms)det=plus(det,scale(prod(A[0][i],prod(A[1][j],A[2][k])),BigInt(sign)));
    let mon=one;for(let v=0;v<k;v++)while(m%primes[v]===0){m/=primes[v];mon=prod(mon,vars[v]);}
    if(m!==1)throw Error("foreign coefficient monomial");R=plus(R,scale(prod(mon,det),BigInt(c)));
  }
  if(plus(L,scale(R,-1n)).size!==0)throw Error("nonzero residual on "+cert.word);
}
function signedLine(p){const b=z=>BigInt(z).toString(36);return [p.word,b(p.scale),p.factors.map(([i,j])=>b(i*8+j)).join('.'),p.terms.map(([bits,m,c])=>[b(bits),b(m),b(c)].join('/')).join(',')].join(':');}
function readLine(line){const z=s=>{const neg=s.startsWith('-');if(neg)s=s.slice(1);if(!/^[0-9a-z]+$/.test(s))throw Error('invalid base36');let x=0n;for(const c of s)x=36n*x+BigInt(parseInt(c,36));return neg?-x:x;};const [word,k,fs,ss]=line.split(':');const factors=fs.split('.').map(s=>{const v=Number(z(s));return [Math.floor(v/8),v%8];});return {word,degree:factors.length,scale:z(k).toString(),factors,terms:ss.split(',').map(t=>{const [a,m,c]=t.split('/').map(z);return [Number(a),Number(m),c.toString()];})};}
const [mode,file,deg]=process.argv.slice(2);for(const line of readFileSync(file,'utf8').trim().split('\n')){if(mode==='verify'){validateCubicCertificate(readLine(line));continue;}const p=gramProof(line,+(deg||3));if(p){validateCubicCertificate(p);const saved=signedLine(p);validateCubicCertificate(readLine(saved));console.log(saved);}else console.error(line);}
