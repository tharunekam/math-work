// Recheck the full lower orbit recurrence directly from the two signed Gram banks.
// node verify-lower-anchor-cover.mjs seven-anchor-word-banks.json four-hue-seven.gram anchored-five-hue.gram
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

const bank=JSON.parse(readFileSync(process.argv[2],"utf8"));
const grams=process.argv.slice(3).flatMap(path=>readFileSync(path,"utf8").split(/\r?\n/).filter(s=>s&&!s.startsWith("#")).map(s=>s.split(":")[0]));
function vertices(n){return Array.from({length:n},(_,i)=>i);}
function edge(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-1-i)/2+j-i-1;}
function inclusion(n,sites){const r=[];for(let i=0;i<sites.length;i++)for(let j=i+1;j<sites.length;j++)r.push(edge(n,sites[i],sites[j]));return r;}
function permutations(s){return !s.length?[[]]:s.flatMap((x,i)=>permutations(s.filter((_,j)=>i!==j)).map(v=>[x,...v]));}
const plans=Array.from({length:8},(_,n)=>permutations(vertices(n)).map(s=>inclusion(n,s)));
const drop=Array.from({length:8},(_,n)=>vertices(n).map(i=>inclusion(n,vertices(n).filter(j=>j!==i))));
function code(w,positions,radix){
  const f=[-1,-1,-1,-1,-1];let result=0,next=0;
  for(const j of positions){const z=w[j];if(f[z]<0)f[z]=next++;result=radix*result+f[z];}
  return result;
}
function rawWord(id,radix,length){
  const a=Array(length);for(let i=length-1;i>=0;i--){a[i]=id%radix;id=Math.floor(id/radix);}return a;
}
function roots(radix){
  const known=new Set(),w=[];
  for(let id=0;id<radix**6;id++){
    const word=rawWord(id,radix,6);const normalized=code(word,plans[4][0],radix);
    if(normalized===0||known.has(normalized))continue;
    let best=Infinity;for(let p of plans[4]){const u=code(word,p,radix);known.add(u);if(u<best)best=u;}
    w.push(rawWord(best,radix,6));
  } return w;
}
function dictionary(words,n,k,needed){
  const d=new Map();for(const [i,w] of words.entries())for(const p of plans[n]){
    const c=code(w,p,k);if(!needed||needed.has(c))d.set(c,i);
  }return d;
}
function siteStar(w,n,k,star){
  const val=Array(n);for(let i=0;i<n;i++){val[i]=star%k;star=Math.floor(star/k);}
  let z=[],a=0;for(let i=0;i<n;i++){for(let j=i+1;j<n;j++)z.push(w[a++]);z.push(val[i]);}return z;
}
function step(n,k,base,kept,refuted){
  const prev=dictionary(base,n,k),needed=new Set();
  let mature=0;
  for(const row of base)for(let star=0;star<k**n;star++){
    const ext=siteStar(row,n,k,star),order=n+1;
    if(!drop[order].every(p=>prev.has(code(ext,p,k))))continue;
    mature++;needed.add(code(ext,plans[order][0],k));
  }
  const yes=dictionary(kept,n+1,k,needed),no=dictionary(refuted,n+1,k,needed);
  const pos=new Set(),neg=new Set();
  for(const z of needed){
    assert(yes.has(z)!==no.has(z),"ambiguous/unexplained extension at order "+(n+1)+", k="+k+", id="+z);
    if(yes.has(z))pos.add(yes.get(z));else neg.add(no.get(z));
  }
  assert.equal(pos.size,kept.length);
  return {order:n+1,palette:k,roots:base.length,stars:base.length*k**n,hereditary_stars:mature,
    normalized_stars:needed.size,retained_orbits:pos.size,refuted_orbits:neg.size,all_orbits:pos.size+neg.size};
}
function asWords(xs,k){return xs.filter(w=>Math.max(...[...w].map(Number))<k).map(w=>[...w].map(Number));}
function lowerGram(n,k){return asWords(grams.slice(0,5070).filter(w=>w.length===n*(n-1)/2),k);}
const base4=roots(4),base5=roots(5),five4=asWords(bank.five,4),five5=asWords(bank.five,5),six=asWords(bank.six,4),seven=asWords(bank.seven.map(x=>x.word),4);
assert.deepEqual([base4.length,base5.length,five4.length,five5.length,six.length,seven.length],[21,23,269,678,111,36]);
const fiveExtra=asWords(grams.slice(5070).filter(w=>w.length===10),5);
const checks=[
  step(4,4,base4,five4,lowerGram(5,4)),
  step(4,5,base5,five5,lowerGram(5,4).concat(fiveExtra)),
  step(5,4,five4,six,lowerGram(6,4)),
  step(6,4,six,seven,lowerGram(7,4))];
assert.deepEqual(checks.map(s=>[s.all_orbits,s.retained_orbits,s.refuted_orbits]),[[502,269,233],[944,678,266],[4946,111,4835],[37,36,1]]);
console.log(JSON.stringify({four_site_forbidden:grams[0],stages:checks},null,2));
