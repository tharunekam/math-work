// The finite sign constraints follow the sixteen-label encoding in ../formula.mjs.
// The fifteen-label table has no prescribed turns. Only the two mixed rules are propagated, for two rounds.
function encodeTwoSteps() {
  const n = 15;
  function subsets(size) {
    const out = [];
    function add(prefix, next) {
      if (prefix.length === size) { out.push(prefix); return; }
      for (let a = next; a <= n - size + prefix.length; a++) add([...prefix,a],a+1);
    }
    add([],0);
    return out;
  }
  const ids = new Map(), clauses = [];
  function id(family,...xs) {
    const key = family + xs.join(',');
    if (!ids.has(key)) ids.set(key,ids.size+1);
    return ids.get(key);
  }
  const orient = (a,b,c) => id('o',a,b,c);
  const cup = (a,c,d) => id('u',a,c,d);
  const cap = (a,c,d) => id('v',a,c,d);
  const capFive = (a,d,e) => id('z',a,d,e);
  const endpoint = (a,d) => id('m',a,d);
  const reached = (stage,a,b) => id('r'+stage+'_',a,b);
  const emit = (...literals) => clauses.push(literals);
  const pairs = subsets(2), triples = subsets(3);
  const fourEnds = triples.filter(([a,c]) => a+2<=c);
  const fiveEnds = triples.filter(([a,d]) => a+3<=d);

  for (const [a,b,c] of triples) orient(a,b,c);
  for (const [a,b,c,d] of subsets(4)) {
    const packet = [orient(a,b,c),orient(a,b,d),orient(a,c,d),orient(b,c,d)];
    for (let omit=0; omit<4; omit++) {
      const [x,y,z] = packet.filter((_,i) => i!==omit);
      emit(-x,y,-z);
      emit(x,-y,z);
    }
    emit(-packet[0],-packet[3],cup(a,c,d));
    emit(packet[0],packet[3],cap(a,c,d));
  }
  for (const [a,c,d] of fourEnds) {
    const u=cup(a,c,d), v=cap(a,c,d);
    emit(-u,endpoint(a,d));
    emit(-v,-endpoint(a,d));
    emit(-u,orient(a,c,d));
    emit(-v,-orient(a,c,d));
    for (let e=d+1;e<n;e++) {
      emit(-u,-orient(c,d,e));
      emit(-v,orient(c,d,e),capFive(a,d,e));
    }
  }
  for (const [a,d,e] of fiveEnds) {
    const z=capFive(a,d,e);
    for (let b=a+1;b<e;b++) emit(-z,-orient(a,b,e));
    for (let f=e+1;f<n;f++) emit(-z,orient(d,e,f));
  }

  for (const [a,c,d] of fourEnds) emit(-cup(a,c,d),-reached(2,c,d));
  for (const [a,d,e] of fiveEnds) emit(-capFive(a,d,e),reached(0,d,e));
  for (let stage=0;stage<2;stage++) {
    for (const [a,b] of pairs) emit(-reached(stage,a,b),reached(stage+1,a,b));
    for (const [a,b,c] of triples) {
      const mark = id('posprefix'+stage+'_',a);
      emit(-orient(a,b,c),-reached(stage,b,c),mark);
      emit(orient(a,b,c),-mark,reached(stage+1,b,c));
    }
    for (let a=0;a<n;a++) {
      const mark = id('anyprefix'+stage+'_',a);
      for (let b=a+1;b<n;b++) emit(-reached(stage,a,b),mark);
      for (let c=a+2;c<n;c++) {
        for (let d=c+1;d<n;d++) emit(-cap(a,c,d),-mark,reached(stage+1,c,d));
      }
    }
  }
  return {vars:ids.size,clauses,ids};
}

function admissibleMasks() {
  const masks=[];
  for (let mask=0;mask<8192;mask++) {
    let plus=0, minus=0, admissible=true;
    for (let bit=0;bit<13;bit++) {
      if ((mask>>bit)&1) { plus++;minus=0; } else { minus++;plus=0; }
      if (plus===3 || minus===4) { admissible=false;break; }
    }
    if (admissible) masks.push(mask);
  }
  return masks;
}
export {encodeTwoSteps,admissibleMasks};
