// node verify-seventeen-star-pairs.mjs seven-anchor-word-banks.json seventeen-star-pairs.json
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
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
const roots=JSON.parse(readFileSync(process.argv[2],"utf8")).seven;
const data=JSON.parse(readFileSync(process.argv[3],"utf8"));
for(const g of data.gram)validateCubicCertificate(g);
function pack(a,b){return a.reduceRight((z,x)=>(z<<BigInt(b))+BigInt(x),0n);}
function natural(s){let z=0n;for(const c of s)z=36n*z+BigInt(parseInt(c,36));return z;}
function slots(code,n){let v=natural(code);return Array.from({length:n},()=>{const x=Number(v%16n);v/=16n;return x});}
function ix(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-1-i)/2+j-i-1;}
function digit(s,i){return Math.floor(s/(5**i))%5;}
function pairWord(root,s,t,c){const w=[];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)
  w.push(j<7 ? +root[ix(7,i,j)] : i<7 ? digit(j===7?s:t,i) : c);return w;}
const selected=new Set(data.pairs);assert.equal(selected.size,17);
const seen=new Set(),used=new Set();
for(const q of data.nine_site_cases){
  const key=q.base+"/"+q.s+"."+q.t;
  assert(selected.has(key));assert(q.color>=0&&q.color<5);assert(!seen.has(key+":"+q.color));seen.add(key+":"+q.color);
  const root=roots[q.base],w=pairWord(root.word,q.s,q.t,q.color),target=data.gram[q.gram];
  assert(root.one.includes(q.s+":")&&root.one.includes(q.t+":")&&q.s<q.t);
  assert.equal(pack(w,3),natural(q.outer));
  const n=(1+Math.sqrt(1+8*target.word.length))/2,k=1+Math.max(...[...target.word].map(Number));
  const v=slots(q.sites,n),x=slots(q.colors,k);
  assert(new Set(v).size===n&&v.every(z=>z<9)&&new Set(x).size===k&&x.every(z=>z<5));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)assert.equal(w[ix(9,v[i],v[j])],x[+target.word[ix(n,i,j)]]);
  used.add(q.gram);
}
assert.equal(seen.size,85);assert.equal(used.size,16);
let sets=0,light=0;const owners=new Set();
for(const [b,r] of roots.entries()){
  const stars=r.one.map(s=>+s.split(":")[0]).sort((a,b)=>a-b);
  assert.equal(new Set(stars).size,stars.length);
  for(let i=0;i<stars.length;i++)for(let j=i+1;j<stars.length;j++)
  for(let k=j+1;k<stars.length;k++)for(let l=k+1;l<stars.length;l++){
    sets++;const arr=[stars[i],stars[j],stars[k],stars[l]],freq=Array(5).fill(0);
    for(const c of r.word)freq[+c]++;
    for(const s of arr)for(let t=0;t<7;t++)freq[digit(s,t)]++;
    if(freq.some(v=>v>=14))continue;
    light++;owners.add(b);let hit=false;for(let u=0;u<4;u++)for(let v=u+1;v<4;v++)
      if(selected.has(b+"/"+arr[u]+"."+arr[v]))hit=true;
    assert(hit,"uncovered star set "+b+"/"+arr.join("."));
  }
}
assert.deepEqual([sets,light,owners.size],[2454,69,9]);
console.log(JSON.stringify({roots:roots.length,distinct_star_sets:sets,light_sets:light,light_roots:owners.size,
  selected_pairs:selected.size,join_hue_cases:seen.size,Gram_identities:used.size,
  degree_3:data.gram.filter(g=>g.degree===3).length,degree_4:data.gram.filter(g=>g.degree===4).length,
  signed_summands:data.gram.reduce((s,g)=>s+g.terms.length,0)},null,2));
