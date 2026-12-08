// Usage: node generate-four-hue-root-certificates.mjs L5.json L6.json L7.json [output-folder]
// Inputs from alonamit1729/planar-distance-sets at f60293a1805d5574a842e128c09d9d1d884dc78c.
// First derives complete restricted candidate lists and constructs exact mixed-Gram identities,
// then verifies each identity by a separate sparse expansion and the six permutations of S3.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { createHash } from "node:crypto";
import { join } from "node:path";
function root(path,oid){
 const raw=readFileSync(path);assert.equal(createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex"),oid);
 return JSON.parse(raw);
}
function fourPointRoots(){
 function ps(a){if(!a.length)return [[]];return a.flatMap((v,i)=>ps(a.filter((_,j)=>j!==i)).map(w=>[v,...w]));}
 function slot(i,j){if(i>j)[i,j]=[j,i];return i*(7-i)/2+j-i-1;}
 const perms=ps([0,1,2,3]).map(p=>{let ix=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)ix.push(slot(p[i],p[j]));return ix;});
 function canon(w){let opts=perms.map(ix=>{let map=new Map(),r=[];for(const j of ix){const c=w[j];if(!map.has(c))map.set(c,map.size);r.push(map.get(c));}return r.join("");});return opts.sort()[0];}
 const ws=new Set();function add(w,k){if(w.length===6){if(k>1)ws.add(canon(w));return;}
 for(let c=0;c<=k;c++)add([...w,c],Math.max(c+1,k));}
 add([],0);return {n:4,count:ws.size,patterns:[...ws].sort().map(w=>[...w].map(Number))};
}
function permutations(n) {
  const result=[], order=[];
  function fill(mask) {
    if (order.length===n) { result.push([...order]); return; }
    for (let i=0;i<n;i++) {
      if (mask & (1<<i)) continue;
      order.push(i); fill(mask|(1<<i)); order.pop();
    }
  }
  fill(0); return result;
}
function edge(i,j) { return i<j ? j*(j-1)/2+i : i*(i-1)/2+j; }
function slots(order) {
  const result=[];
  for (let j=1;j<order.length;j++) for (let i=0;i<j;i++) result.push(edge(order[i],order[j]));
  return result;
}
function colex(word,n) {
  const result=Array(word.length);let k=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)result[edge(i,j)]=word[k++];
  return result;
}
function census(parent, next, palette) {
  const n=parent.n, count=n*(n-1)/2, names=new Int8Array(palette);
  function code(word,positions) {
    names.fill(-1);
    let id=0,value=0;
    for(let j=0;j<positions.length;j++){
      const c=word[positions[j]];
      if(names[c]<0)names[c]=id++;
      value=palette*value+names[c];
    }
    return value;
  }
  function digits(value,length) {
    const v=Array(length);
    for(let i=length-1;i>=0;i--){v[i]=value%palette;value=Math.floor(value/palette);}
    return v;
  }
  const perms=permutations(n),labels=perms.map(slots);
  const lookup=new Map(perms.map((p,i)=>[p.join(","),i]));
  const inverse=perms.map(p=>{
    const q=Array(n);
    p.forEach((value,i)=>q[value]=i);
    return lookup.get(q.join(","));
  });
  const orbits=new Map(), bases=[];
  for(const lex of parent.patterns) {
    if(lex.some(c=>c>=palette))continue;
    const raw=colex(lex,n);
    let min=Number.MAX_SAFE_INTEGER;
    for(const P of labels)min=Math.min(min,code(raw,P));
    const word=digits(min,count);
    bases.push({min,word});
    labels.forEach((P,j)=>{
      const key=code(word,P);
      if(!orbits.has(key))orbits.set(key,{min,inverses:[]});
      const entry=orbits.get(key);
      if(entry.min!==min)throw Error("Overlapping base orbits");
      entry.inverses.push(inverse[j]);
    });
  }
  const vertices=Array.from({length:n+1},(_,i)=>i);
  const faces=vertices.map(d=>vertices.filter(i=>i!==d));
  const faceSlots=faces.map(slots);
  const fullPerm=faces.map((f,d)=>perms.map(p=>slots([...p.map(i=>f[i]),d])));
  const allPerm=fullPerm.flat();
  const trueWords=new Set();
  for(const lex of next.patterns) {
    if(lex.some(c=>c>=palette))continue;
    const w=colex(lex,n+1);let min=Number.MAX_SAFE_INTEGER;
    for(const perm of allPerm)min=Math.min(min,code(w,perm));
    trueWords.add(min);
  }
  const counts=Array(palette+1).fill(0),found=new Set();
  let proposed=0,validMarked=0;
  const observed=Array(n+1);
  for(const {min,word} of bases) {
    const candidate=[...word,...Array(n).fill(0)];
    function extensions(i,used,id) {
      if(i<n) {
        for(let c=0;c<Math.min(used+1,palette);c++){
          candidate[count+i]=c;
          extensions(i+1,Math.max(used,c+1),palette*id+c);
        }
        return;
      }
      proposed++;
      for(let omitted=0;omitted<n;omitted++){
        const item=orbits.get(code(candidate,faceSlots[omitted]));
        if(item===undefined)return;
        observed[omitted]=item;
      }
      observed[n]=orbits.get(min);
      validMarked++;
      if(observed.some(face=>face.min<min))return;
      for(let omitted=0;omitted<=n;omitted++){
        const face=observed[omitted];
        if(face.min!==min)continue;
        for(const perm of face.inverses)if(code(candidate,fullPerm[omitted][perm])<id)return;
      }
      if(found.has(id))throw Error("Repeated canonical extension");
      found.add(id);counts[used]++;
    }
    extensions(0,Math.max(...word)+1,min);
  }
  for(const word of trueWords)if(!found.has(word))throw Error("Geometric candidate missing");
  const knownByHue=Array(palette+1).fill(0);
  for(const lex of next.patterns)if(lex.every(c=>c<palette))knownByHue[Math.max(...lex)+1]++;
  const missed=[...found].filter(k=>!trueWords.has(k)).sort((a,b)=>a-b).map(k=>{
  const loss=digits(k,(n+1)*n/2),lex=[];for(let i=0;i<=n;i++)for(let j=i+1;j<=n;j++)lex.push(loss[edge(i,j)]);
  return lex.join("");});
  return {missed,base:n,order:n+1,palette,base_parents:bases.length,
    normalized_base_orders:orbits.size,marked_proposals:proposed,marked_passing:validMarked,
    candidate_orbits:found.size,by_hues:counts,retained_orbits:trueWords.size,
    retained_by_hues:knownByHue,other_orbits:found.size-trueWords.size};
}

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
  const basis=new Map(),nt=gs.length+1,nm=monos.length,last=nm+gs.length;
  function vec(p,j){const row=[...monos.map(m=>BigInt(p.get(m)||0)),...Array(nt).fill(0n)];row[nm+j]=1n;return row;}
  function cancel(row,pivot,base){const r=row[pivot],l=base[pivot],d=gcd(l,r),a=l/d,b=r/d;
    let g=0n;for(let j=pivot;j<row.length;j++){row[j]=a*row[j]-b*base[j];if(g!==1n)g=gcd(g,row[j]);}
    if(g>1n)for(let j=pivot;j<row.length;j++)row[j]/=g;
  }
  function reduce(row,make){for(let j=0;j<nm;j++){if(row[j]===0n)continue;if(basis.has(j))cancel(row,j,basis.get(j));else{if(make)basis.set(j,row);return false;}}return true;}
  for(let j=0;j<gs.length;j++)reduce(vec(gs[j].p,j),true);
  const facs=[];for(let i=0;i<k;i++)facs.push({ij:[i,0],p:x[i]});for(let i=0;i<k;i++)for(let j=0;j<i;j++)facs.push({ij:[i,j+1],p:add(x[i],x[j],-1)});
  let best=null;
  for(const fs of multiset(facs,degree)){const poly=fs.reduce((p,a)=>mul(p,a.p),one);const v=vec(poly,gs.length);if(!reduce(v,false))continue;
    if(v[last]<0n)for(let j=nm;j<v.length;j++)v[j]=-v[j];
    const terms=[];for(let i=0;i<gs.length;i++)if(v[nm+i])terms.push([gs[i].pack,gs[i].shift,(-v[nm+i]).toString()]);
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
const [p5,p6,p7,folder]=process.argv.slice(2);
const lower=[fourPointRoots(),root(p5,"8ea77db1b88beeb8e667affba9e8405cbf9a7390"),root(p6,"f1f9493e2d76640b782bba91c7ecc6019d818ae4"),root(p7,"ab9db2a15ace697740f3dee3af1516301d498f41")];
const stats=[],sources=[["000000"]];
for(let i=1;i<lower.length;i++){
 const {missed,...row}=census(lower[i-1],lower[i],4);sources.push(missed);stats.push(row);
}
assert.deepEqual(sources.map(a=>a.length),[1,233,4835,1]);
const all=sources.flat().map(w=>{const r=gramProof(w,3)||gramProof(w,4)||gramProof(w,5);assert.ok(r,w);validateCubicCertificate(r);return r;});
const degrees={};for(const g of all)degrees[g.degree]=(degrees[g.degree]||0)+1;
assert.deepEqual(degrees,{3:5048,4:22});
const terms=all.reduce((t,g)=>t+g.terms.length,0);
assert.equal(terms,77488);
const report={stats,source_rows:sources.map(a=>a.length),number_of_identities:all.length,degrees,number_of_summands:terms};
console.log(JSON.stringify(report,null,2));
if(folder){mkdirSync(folder,{recursive:true});writeFileSync(join(folder,"summary.json"),JSON.stringify(report,null,2)+"\n");
 writeFileSync(join(folder,"gram-identities.jsonl"),all.map(x=>JSON.stringify(x)).join("\n")+"\n");
}
