"use strict";

// Replay the finite parse-tree key on every two-nonterminal CNF grammar
// over terminals 1 and 4, as well as two recursive three-rule families.
function auditGrammar(n, terms, pairs, base, J, totals) {
  const lang = Array.from({length:n}, () => Array.from({length:J+1}, () => new Map()));
  for (const [x,d] of terms) lang[x][1].set(d.toString(36), {d});
  for (let h=2; h<=J; h++) for (const [x,y,z] of pairs)
    for (let i=1; i<h; i++) for (const [v] of lang[y][i]) for (const [w] of lang[z][h-i])
      if (!lang[x][h].has(v+w)) lang[x][h].set(v+w,{y,z,v,w});
  function choose(x,w,u,s) {
    const t=lang[x][w.length].get(w);
    if (lang[x][w.length].size<=1) throw Error("inactive occurrence");
    if (t.d!==undefined) return ["terminal",x,t.d,s.length];
    if (lang[t.y][t.v.length].size>1) return choose(t.y,t.v,u,t.w+s);
    if (lang[t.z][t.w.length].size>1) return choose(t.z,t.w,u+t.v,s);
    return ["binary",x,t.y,t.z,t.v.length,t.w.length,s.length];
  }
  for (let x=0; x<n; x++) {
    const words=lang[x].flatMap(m=>Array.from(m.keys()));
    if (!words.length || words.some(w=>w[0]==="0")) continue;
    totals.canonicalNonempty++;
    const sites=words.map(w=>Array.from(w).reduce((s,c)=>s*base+parseInt(c,36),0));
    if (new Set(sites).size!==words.length) throw Error("noncanonical words");
    const sums=new Set(); let good=true;
    outer: for (let i=0; i<sites.length; i++) for (let j=i; j<sites.length; j++)
      for (let k=j;k<sites.length;k++) {
        const v=sites[i]+sites[j]+sites[k];
        if (sums.has(v)) {good=false; break outer;}
        sums.add(v);
      }
    if (!good) continue;
    totals.b3++; totals.maxSites=Math.max(totals.maxSites,sites.length);
    totals.verifiedTriples+=sums.size;
    const keys=new Set();
    for (const w of words) {
      const key=lang[x][w.length].size===1?["initial",w.length]:choose(x,w,"","");
      const id=JSON.stringify(key);
      if (keys.has(id)) throw Error("different words have same key: "+id);
      keys.add(id);totals[key[0]]++;
    }
    const upper=J+1+terms.length*(J+1)+pairs.length*(J+1)**3;
    if (words.length>upper) throw Error("cubic count failed");
  }
}
const J=5,base=16;
const receipts={grammars:0,canonicalNonempty:0,b3:0,maxSites:0,verifiedTriples:0,initial:0,terminal:0,binary:0};
const terms=[],pairs=[];
for(let x=0;x<2;x++){for(const d of [1,4]) terms.push([x,d]);
  for(let y=0;y<2;y++) for(let z=0;z<2;z++) pairs.push([x,y,z]);}
for(let mask=0;mask<4096;mask++){
  auditGrammar(2,terms.filter((_,i)=>mask>>i&1),pairs.filter((_,i)=>mask>>(4+i)&1),base,J,receipts);
  receipts.grammars++;
}
// Sites are powers of four; the active terminal travels through zero suffixes.
auditGrammar(2,[[0,1],[0,4],[1,0]],[[0,0,1]],base,J,receipts);receipts.grammars++;
// Distinct productions encode an active binary step on two rigid children.
auditGrammar(4,[[1,1],[2,0],[3,4]],[[0,1,2],[0,3,2],[0,0,2]],base,J,receipts);receipts.grammars++;
if (!receipts.binary || !receipts.terminal || !receipts.initial) throw Error("unexercised constructor");
console.log(JSON.stringify({base,J,...receipts},null,2));
