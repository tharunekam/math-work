import {readFileSync} from 'node:fs';
import {cascade} from './domains.mjs';
const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const expected=read('./results.json').physical_tests;
const models=read('./models.json');
const bit=i=>1<<i;
function* vertices(mask) {
  for (; mask; mask&=mask-1) yield 31-Math.clz32(mask & -mask);
}
const degree=mask=>[...vertices(mask)].length;
function verify(model) {
  const {name,rows,depths}=model, n=rows.length, all=bit(n)-1;
  const degrees=rows.map(degree), graphAdj=(a,b)=>Boolean(rows[a]&bit(b));
  const lows=degrees.flatMap((d,i)=>d===2?[i]:[]);
  for (let i=0; i<n; i++) {
    if (graphAdj(i,i) || degrees[i]<2) throw Error('loop or invalid degree');
    for (let j=0; j<n; j++) {
      if (graphAdj(i,j)!==graphAdj(j,i)) throw Error('asymmetric graph');
      if (graphAdj(i,j) && degrees[i]>=4 && degrees[j]>=4) throw Error('adjacent high vertices');
    }
    for (const length of depths) {
      function closes(v,seen,left) {
        if (!left) return graphAdj(v,i);
        for (const w of vertices(rows[v]&~seen)) {
          if (closes(w,seen|bit(w),left-1)) return true;
        }
        return false;
      }
      if (closes(i,bit(i),length)) throw Error('model contains a forbidden cycle');
    }
  }
  if (lows.length>2 || lows.some(v=>lows.some(w=>graphAdj(v,w)))) throw Error('invalid low vertices');
  for (const v of lows) for (const w of vertices(rows[v])) {
    if (degrees[w]>3) throw Error('high neighbor of a low vertex');
  }
  const score={name,order:n,depths,paths:0,checks:0,forcedEdges:0,forcedLows:0};
  function sample(path) {
    score.paths++;
    const actual=Array.from({length:n},(_,i)=>
      path.reduce((mask,w,j)=>mask | (graphAdj(path[i],w)?bit(j):0),0));
    const chords=[];
    for (let i=0; i<n; i++) for (let j=i+2; j<n; j++) {
      if (actual[i]&bit(j)) chords.push([i,j]);
    }
    const count=bit(chords.length);
    const masks=count<=128?Array.from({length:count},(_,i)=>i)
      :Array.from({length:128},(_,i)=>(Math.imul(i+score.paths,2654435761)>>>0)%count);
    for (const mask of masks) {
      const known=Array(n).fill(0);
      function edge(u,v) { known[u]|=bit(v); known[v]|=bit(u); }
      for (let i=1; i<n; i++) edge(i-1,i);
      for (const k of vertices(mask)) edge(...chords[k]);
      const eligible=lows.map(v=>path.indexOf(v)).filter(i=>degree(known[i])===2);
      for (let subset=0; subset<bit(eligible.length); subset++) {
        const marks=eligible.reduce((m,label,i)=>m|((subset&bit(i))?bit(label):0),0);
        const result=cascade(n,known,marks,[],{capacity:n,depths,
          onEdge(u,v) {
            if (!(actual[u]&bit(v))) throw Error('inferred an absent physical edge');
            score.forcedEdges++;
          },
          onLow(labels) {
            for (const i of vertices(labels)) {
              if (degrees[path[i]]!==2) throw Error('inferred an incorrect degree');
              score.forcedLows++;
            }
          },
        });
        if (result.closed) throw Error('refuted a physical graph: '+result.why);
        score.checks++;
      }
    }
  }
  function visit(path,seen) {
    if (seen===all) { sample(path); return; }
    for (const w of vertices(rows[path.at(-1)]&~seen)) visit([...path,w],seen|bit(w));
  }
  for (let start=0; start<n; start++) visit([start],bit(start));
  return score;
}
for (let i=0; i<models.length; i++) {
  const actual=verify(models[i]);
  if (JSON.stringify(actual)!==JSON.stringify(expected[i])) throw Error('physical model regression');
  console.log(JSON.stringify(actual));
}
