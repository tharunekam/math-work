// Exact integer replay for the local radius-seven theorem. Run with Node 20+.
import assert from "node:assert/strict";

const identity = [1n, 0n, 0n, 1n];
const S = [0n,-1n,1n,0n], T = [1n,1n,0n,1n];
const C = [3n,1n,1n,0n], B = [10n,3n,3n,1n];
const block = [0,1,0,1,0,1,0,2,0,2,0,2];
const inverse = ([a,b,c,d]) => [d,-b,-c,a].map(x=>x/(a*d-b*c));
const letters = [S,inverse(S),T,inverse(T)];

function mul([a,b,c,d],[e,f,g,h]) {
  return [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
}
function reduceMatrix(x,n,projective) {
  const y = n ? x.map(v=>(v%n+n)%n) : x;
  if (!projective) return y;
  const negative = y.map(v=>n ? (n-v)%n : -v);
  for (let i=0;i<4;i++) {
    if (y[i]!==negative[i]) return negative[i]<y[i] ? negative : y;
  }
  return y;
}
function ball(n,r,projective) {
  const first=reduceMatrix(identity,n,projective);
  const entries=[{matrix:first,word:""}], distance=new Map([[first.join(),0]]);
  for(let i=0;i<entries.length;i++){
    const {matrix,word}=entries[i]; if(word.length===r)continue;
    for(let j=0;j<4;j++){
      const y=reduceMatrix(mul(matrix,letters[j]),n,projective),k=y.join();
      if(distance.has(k))continue;
      distance.set(k,word.length+1);entries.push({matrix:y,word:word+"SsTt"[j]});
    }
  }
  return {entries,distance};
}

// Encode the C2 syllable as 0 and the two nontrivial C3 syllables as 1,2.
function appendSyllable(stack,v) {
  const last=stack.at(-1);
  if(v===0){
    if(last===0)stack.pop(); else stack.push(0);
  }else if(last===1||last===2){
    stack.pop(); const sum=(last+v)%3; if(sum)stack.push(sum);
  }else stack.push(v);
}
function normalForm(matrix) {
  let [a,b,c,d]=matrix; assert.equal(a*d-b*c,1n);
  const syllables=[];
  function appendTranslation(k) {
    if(k>=0n)for(let j=0n;j<k;j++){appendSyllable(syllables,0);appendSyllable(syllables,1);}
    else for(let j=0n;j>k;j--){appendSyllable(syllables,2);appendSyllable(syllables,0);}
  }
  while(c!==0n){
    const k=a/c;
    appendTranslation(k);appendSyllable(syllables,0);
    [a,b,c,d]=[-c,-d,a-k*c,b-k*d];
  }
  appendTranslation(b/d);
  return syllables;
}
function edgeDistances(syllables,initial=[0,1]) {
  let [d0,d1]=initial;
  for(const v of syllables){
    if(v===0){[d0,d1]=[d1,d0];continue;}
    if(v===1){const x=Math.min(d0+2,d1+1);[d0,d1]=[x,x+1];}
    else{const x=Math.min(d0+1,d1+2);[d0,d1]=[x+1,x];}
  }
  return [d0,d1];
}
function conjugateProductLength(left,right,j) {
  const stack=[...left];
  for(let i=0;i<j;i++)for(const v of block)appendSyllable(stack,v);
  for(const v of right)appendSyllable(stack,v);
  return edgeDistances(stack)[0];
}
function shortConjugator(x) {
  const [a,b,c,d]=x;
  let best=null,height=Infinity;
  for(let i=-80;i<=80;i++)for(let j=-80;j<=80;j++){
    const f=a*i+b*j,h=c*i+d*j;
    if(f*j-h*i!==1)continue;
    const score=Math.max(Math.abs(i),Math.abs(j),Math.abs(f),Math.abs(h));
    if(score<height){best=[f,i,h,j].map(BigInt);height=score;}
  }
  assert.ok(best);
  assert.deepEqual(mul(mul(best,C),inverse(best)),x.map(BigInt));
  return best;
}
function conjugators(H) {
  const out=[];
  for(let a=-H;a<=H;a++){
    const d=3-a; if(Math.abs(d)>H)continue;
    for(let b=-H;b<=H;b++){
      if(b===0){assert.notEqual(a*d,-1);continue;}
      const c=(a*d+1)/b;
      if(!Number.isInteger(c)||Math.abs(c)>H)continue;
      const x=[a,b,c,d],p=shortConjugator(x);
      out.push({x,p,left:normalForm(p),inverse:inverse(p)});
    }
  }
  return out;
}
function add(profile,r,d) {
  const h=profile[r]??={};
  h[d]=(h[d]??0)+1;
}
assert.deepEqual(normalForm(B),block);
assert.deepEqual(edgeDistances(block,[1,0]),[9,8]);
for(const v of ball(0n,14,true).entries)
  assert.equal(edgeDistances(normalForm(v.matrix))[0],v.word.length);

const candidates=conjugators(84), projected=ball(0n,7,true);
const signed=ball(0n,7,false);
const at33=ball(33n,100,true),signed33=ball(33n,100,false);
assert.equal(at33.distance.size,15840);assert.equal(signed33.distance.size,31680);
const profile={},signedProfile={},offset=new Map(),escape=[],signedEscape=[];
let largestCutoff=0;
for(const {matrix:g,word} of projected.entries){
  const terms=candidates.map(({left,inverse:pInv})=>{
    const right=normalForm(mul(pInv,g));
    const cutoff=2+Math.ceil((left.length+1)/12)+Math.ceil((right.length+1)/12);
    return {left,right,cutoff};
  });
  const end=Math.max(...terms.map(t=>t.cutoff));
  largestCutoff=Math.max(largestCutoff,end);
  const minima=[];
  for(let j=2;j<=end;j++){
    let best=Infinity;
    for(const t of terms)best=Math.min(best,conjugateProductLength(t.left,t.right,j)-8*j);
    minima.push(best);
  }
  assert.equal(new Set(minima).size,1);
  const d=minima[0];assert.ok(d<=1);
  add(profile,word.length,d);offset.set(g.join(),d);
  const image=reduceMatrix(g.map(x=>10n*x),33n,true);
  assert.equal(at33.distance.get(image.join())-16,d);
  if(d>0)escape.push(word);
}
for(const {matrix:g,word} of signed.entries){
  const d=offset.get(reduceMatrix(g,0n,true).join());
  assert.ok(d!==undefined);add(signedProfile,word.length,d);
  const image=reduceMatrix(g.map(x=>10n*x),33n,false);
  assert.equal(signed33.distance.get(image.join())-16,d);
  if(d>0)signedEscape.push(word);
}
assert.deepEqual(escape.sort(),["TTTTTTT","ttttttt"]);
assert.deepEqual(signedEscape.sort(),["TTTTTTT","ttttttt"]);
console.log(JSON.stringify({candidate_count:candidates.length,
  projective_vertices:projected.entries.length,signed_vertices:signed.entries.length,
  largest_stabilization_cutoff:largestCutoff,profile,signedProfile,escape,signedEscape},null,2));
