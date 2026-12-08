// Usage: node count-five-hue-six-candidates.mjs L5.json L6.json [5|6]
// Use the exact published git blobs identified below. Input is the source pair's
// edge-lex pattern table. Candidate matching is up to site and hue permutations.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import assert from "node:assert/strict";

function readBlob(path, oid) {
  const data = readFileSync(path);
  const actual = createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex");
  assert.equal(actual, oid);
  return JSON.parse(data);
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
  return {base:n,order:n+1,palette,base_parents:bases.length,
    normalized_base_orders:orbits.size,marked_proposals:proposed,marked_passing:validMarked,
    candidate_orbits:found.size,by_hues:counts,retained_orbits:trueWords.size,
    retained_by_hues:knownByHue,other_orbits:found.size-trueWords.size};
}

const [parentPath, nextPath, paletteText = "5"] = process.argv.slice(2);
const palette = Number(paletteText);
assert.ok(palette === 5 || palette === 6);
const parent = readBlob(parentPath, "8ea77db1b88beeb8e667affba9e8405cbf9a7390");
const next = readBlob(nextPath, "f1f9493e2d76640b782bba91c7ecc6019d818ae4");
const result = census(parent, next, palette);
const expected = palette === 5 ? [122753, 1620, 121133] : [537230, 20229, 517001];
assert.deepEqual([result.candidate_orbits, result.retained_orbits, result.other_orbits], expected);
console.log(JSON.stringify(result, null, 2));
