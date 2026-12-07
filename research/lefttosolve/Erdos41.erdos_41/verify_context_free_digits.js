// Node 18+; no dependencies. Finite checks for ContextFreeDigitBounds.md.
"use strict";

function insist(value, label) {
  if (!value) throw Error(label);
}
function gapLimit(values) {
  const seen = new Map();
  let maximum = 0;
  for (let i = 0; i < values.length; ++i) {
    for (let j = 0; j < i; ++j) {
      const gap = Math.abs(values[i] - values[j]);
      insist(gap > 0, "repeated value");
      const count = (seen.get(gap) || 0) + 1;
      seen.set(gap, count);
      maximum = Math.max(maximum, count);
    }
  }
  return Math.max(1, maximum);
}

function grammarAudit(rules, symbols, J) {
  const derivations = Array.from({length: symbols}, () =>
    Array.from({length: J + 1}, () => new Map()));
  for (let length = 1; length <= J; ++length) {
    rules.forEach(([X, Y, Z], id) => {
      const words = derivations[X][length];
      if (Z === undefined) {
        if (length === 1) words.set(Y, [id, 0]);
        return;
      }
      for (let t = 1; t < length; ++t) {
        for (const left of derivations[Y][t].keys())
          for (const right of derivations[Z][length-t].keys())
            words.set(left+right, [id, t]);
      }
    });
  }
  const accepted = new Set(derivations[0].flatMap(m => Array.from(m.keys())));
  insist([...accepted].every(w => w[0] !== "0"), "noncanonical grammar");
  const g = gapLimit([...accepted].map(w => parseInt(w, 7)));
  const contexts = new Map(), certificates = new Map();
  let direct = 0, checkedPairs = 0;
  function deepest(X, word, u, v) {
    const [id, t] = derivations[X][word.length].get(word);
    const [,Y,Z] = rules[id];
    if (Z !== undefined) {
      const left = word.slice(0,t), right = word.slice(t);
      if (derivations[Y][t].size > 1) return deepest(Y,left,u,right+v);
      if (derivations[Z][right.length].size > 1) return deepest(Z,right,u+left,v);
    }
    return {X,word,u,v,id,t};
  }
  for (const w of accepted) {
    if (derivations[0][w.length].size === 1) { ++direct; continue; }
    const {X,word,u,v,id,t} = deepest(0,w,"","");
    const key = [X,word.length,v.length].join("/");
    const cert = [id,word.length,v.length,t].join("/");
    if (!contexts.has(key)) contexts.set(key,new Set());
    contexts.get(key).add(u+"|"+v);
    if (!certificates.has(cert)) certificates.set(cert,new Set());
    certificates.get(cert).add(w);
    const [a,b] = derivations[X][word.length].keys();
    insist(a !== b && accepted.has(u+a+v) && accepted.has(u+b+v), "bad substitution");
    insist(parseInt(u+a+v,7)-parseInt(u+b+v,7) ===
      7**v.length*(parseInt(a,7)-parseInt(b,7)), "bad difference");
    ++checkedPairs;
  }
  for (const bucket of [...contexts.values(), ...certificates.values()])
    insist(bucket.size <= g, "exterior or encoding overflow");
  const Q = rules.filter(r=>r.length===2).length, P=rules.length-Q;
  insist(direct <= J && accepted.size <= J + g*(P*(J+1)*J*(J-1)/6+Q*J), "bound");
  return {g, words:accepted.size, checkedPairs, nontrivial:[...contexts.values()].some(x=>x.size>1)};
}

function automataAudit() {
  const base=3, horizon=5;
  let machines=0, nonempty=0, multiplePrefixes=0;
  for (let transitions=0; transitions<64; ++transitions) {
    for (let mask=0; mask<4; ++mask) {
      const state = [0], widths=Array(horizon+1).fill(0), accepted=[];
      const counts = [[],[]];
      for (let a=1; a<base**horizon; ++a) {
        const s = transitions >> (base*state[Math.floor(a/base)] + a%base) & 1;
        state[a]=s; counts[s].push(a);
        if (mask >> s & 1) { accepted.push(a); ++widths[a.toString(base).length]; }
      }
      const g=gapLimit(accepted);
      const limit=(base+1)*g*2+base;
      insist(Math.max(...widths)<=limit,"DFA width bound");
      const small=[];
      for (const bucket of counts)
        for (const a of bucket) {
          const length=a.toString(base).length;
          small[a]=bucket.filter(x=>x<base**length).length<=g;
        }
      for (const a of accepted) {
        let prefix=0;
        const w=a.toString(base);
        for (const digit of w) {
          prefix=prefix*base+Number(digit);
          if (!small[prefix]) {
            const len=w.length-prefix.toString(base).length;
            const compatible=accepted.filter(x=>Math.floor(x/base**len)===prefix);
            insist(compatible.length===1,"nonsmall prefix had two suffixes");
            ++multiplePrefixes; break;
          }
        }
      }
      ++machines;
      if(accepted.length) ++nonempty;
    }
  }
  return {machines,nonempty,wordsWithNonsmallPrefix:multiplePrefixes};
}

function taggedExample() {
  const sites=[];
  const k=256n;
  for(let i=0;i<=7;++i) for(let j=0;j<=7;++j) {
    sites.push(k**BigInt(3*i+2*j+3) + 4n*k**BigInt(i+2*j+2) +
      16n*k**BigInt(i+j+1) + 64n*k**BigInt(i));
  }
  const triples=new Set();
  for(let a=0;a<sites.length;++a) for(let b=0;b<=a;++b) for(let c=0;c<=b;++c) {
    const sum=sites[a]+sites[b]+sites[c];
    insist(!triples.has(sum),"tagged ordinary triple collision");
    triples.add(sum);
  }
  function size(J) {
    let count=0;
    for(let i=0;3*i+4<=J;++i) count+=Math.floor((J-4-3*i)/2)+1;
    return count;
  }
  return {sites:sites.length,distinctTriples:triples.size,countsAt100And1000:[size(100),size(1000)]};
}
function run(){
  const powers=[[0,"1"],[0,1,2],[1,"1"],[2,"0"],[2,2,2]];
  const full=[[0,"1"],[0,"2"],[0,0,0]];
  const samples=[grammarAudit(powers,3,8),grammarAudit(full,1,7)];
  let seed=337;
  function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n);}
  for(let s=0;s<160;++s){
    const rules=[[0,"1"],[1,"2"],[2,"3"]];
    for(let i=0;i<4;++i) rules.push([random(3),random(3),random(3)]);
    for(let i=0;i<2;++i) if(random(2))rules.push([random(3),String(random(3)+1)]);
    samples.push(grammarAudit(rules,3,5));
  }
  return {grammars:samples.length,acceptedWords:samples.reduce((n,x)=>n+x.words,0),
    verifiedSubstitutions:samples.reduce((n,x)=>n+x.checkedPairs,0),
    gOneGrammars:samples.filter(x=>x.g===1).length,
    grammarsWithMultipleExteriors:samples.filter(x=>x.nontrivial).length,
    dfa:automataAudit(),quadraticB3:taggedExample()};
}
console.log(JSON.stringify(run(),null,2));