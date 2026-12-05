// Run with Node 20+; all entries in the radius-10 integer balls are below 2^10.
import assert from "node:assert/strict";

const alphabet = "SsTt";
const definingWord = "STTTTsttttsTTTTstttt";

function model(n, b) {
  const mod = x => n ? ((x % n) + n) % n : x;
  const identity = [1,0,0,1];
  const S = [0,mod(-1),1,0];
  const product = (x,y) => [
    mod(x[0]*y[0]+x[1]*y[2]), mod(x[0]*y[1]+x[1]*y[3]),
    mod(x[2]*y[0]+x[3]*y[2]), mod(x[2]*y[1]+x[3]*y[3])];
  const inverse = x => [x[3],mod(-x[1]),mod(-x[2]),x[0]];
  const B = b.map(mod);
  const letters = [S,inverse(S),B,inverse(B)];
  const word = w => [...w].reduce((x,c) => product(x,letters[alphabet.indexOf(c)]),identity);
  function bfs(cutoff) {
    let layer = [identity];
    const seen = new Map([[identity.join(),0]]), histogram = [1];
    for (let d=1;d<=cutoff;d++) {
      const next=[];
      for (const x of layer) for (const l of letters) {
        const y=product(x,l),k=y.join();
        if(seen.has(k)) continue;
        seen.set(k,d); next.push(y);
      }
      if (!next.length) break;
      histogram.push(next.length); layer=next;
    }
    return {seen,histogram};
  }
  return {word,bfs};
}

const registered = [1,1,0,1], altered = [1,6,5,31];
const integer=model(0,registered), original=model(27,registered), changed=model(27,altered);
const universal=integer.bfs(10), finite=original.bfs(10), alt=changed.bfs(10);
const expected=[1,4,11,20,32,52,84,136,220,356,576];
assert.deepEqual(universal.histogram,expected);
assert.deepEqual(finite.histogram,expected);
assert.deepEqual(alt.histogram,[...expected.slice(0,10),566]);
assert.equal(universal.seen.size,1492);
assert.deepEqual(changed.word(definingWord),[1,0,0,1]);
assert.deepEqual(original.word(definingWord),[10,18,18,19]);
assert.deepEqual(model(9,altered).word("STTTTsttt"),registered);
assert.deepEqual(model(9,altered).word("TTT"),[1,0,3,1]);
const inverseWord = w => [...w].reverse().map(c=>alphabet[alphabet.indexOf(c)^1]).join("");
const toggle = w => w.replace(/[Ss]/,c=>c==="S"?"s":"S");
const pairs = new Map();
for(let i=0;i<definingWord.length;i++){
  const rotation=definingWord.slice(i)+definingWord.slice(0,i);
  const x=rotation.slice(0,10),y=inverseWord(rotation.slice(10));
  for(const [a,b] of [[x,y],[toggle(x),toggle(y)]]){
    const v=original.word(a),w=original.word(b);
    assert.equal(finite.seen.get(v.join()),10);
    assert.equal(finite.seen.get(w.join()),10);
    assert.notDeepEqual(v,w);
    assert.deepEqual(changed.word(a),changed.word(b));
    const key=[v.join(),w.join()].sort().join("/");
    if(!pairs.has(key))pairs.set(key,{a,b,v,w});
  }
}
assert.equal(pairs.size,10);
assert.equal(new Set([...pairs.values()].flatMap(x=>[x.v.join(),x.w.join()])).size,20);

const Q=t=>2n+(t*t-3n)*(t*t*t-2n*t)**2n;
const F=c=>Q(c*c+c+2n);
const traceDerivative=t=>2n*t*(t**3n-2n*t)**2n+
  2n*(t*t-3n)*(t**3n-2n*t)*(3n*t*t-2n);
assert.equal(F(5n)%81n,0n);
assert.equal(11n*traceDerivative(32n)%9n,3n);
const levels=[];
let c=5n;
for(let e=3;e<=22;e++){
  const n=3n**BigInt(e);
  assert.equal(F(c)%n,0n); assert.equal(c%27n,5n);
  levels.push({e,n:n.toString(),c:(c%n).toString(),trace:((c*c+c+2n)%n).toString()});
  const candidates=[0n,1n,2n].map(i=>c+i*n/3n).filter(z=>F(z)%(3n*n)===0n);
  assert.equal(candidates.length,1); c=candidates[0];
}
console.log(JSON.stringify({registered:finite.histogram,altered:alt.histogram,
  registered_word:original.word(definingWord),altered_word:changed.word(definingWord),
  forced_pairs:[...pairs.values()],levels},null,2));
