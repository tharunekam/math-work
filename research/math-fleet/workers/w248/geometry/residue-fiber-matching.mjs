import assert from 'node:assert/strict';
const positiveMod = (x,n) => ((x%n)+n)%n;

export function residuePacket(n,layer,upper,savePairs=false) {
  const md=x=>positiveMod(x,n);
  const key=x=>{
    const y=x.map(a=>md(-a));
    return x.join(',') < y.join(',') ? x.join(',') : y.join(',');
  };
  const plane=([a,b,c,d])=>a===d || md(a+d)===0;
  const mat=k=>k.split(',').map(Number);
  const neighbors=([a,b,c,d])=>[
    [a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c],
    [a+c,b+d,c,d],[a-c,b-d,c,d],[-c,-d,a,b]
  ].map(y=>y.map(md));
  const X=new Set(layer.filter(x=>!plane(x)).map(key));
  const U=new Set(upper.filter(x=>!plane(x)).map(key));
  const Y=new Set(), Q=new Set();
  const usable=y=>!plane(y) && !U.has(key(y));
  const enclose=y=>{ for (const q of neighbors(y)) if (plane(q)) Q.add(key(q)); };
  for (const k of X) for (const y of neighbors(mat(k))) if (usable(y)) Y.add(key(y));
  for (const k of Y) enclose(mat(k));
  for (const grow of [true,false]) {
    for (const k of [...Q]) for (const y of neighbors(mat(k))) {
      if (!usable(y)) continue;
      if (!grow && !neighbors(y).filter(plane).every(q=>Q.has(key(q)))) continue;
      Y.add(key(y));
      enclose(y);
    }
  }
  const M=new Map();
  function augment(k,visited) {
    for (const y of neighbors(mat(k))) {
      const id=key(y);
      if (!Y.has(id) || visited.has(id)) continue;
      visited.add(id);
      const prev=M.get(id);
      if (prev===undefined || augment(prev,visited)) {
        M.set(id,k);
        return true;
      }
    }
    return false;
  }
  const sources=new Set([...X,...Q]);
  for (const k of sources) augment(k,new Set());
  for (const [y,x] of M) {
    assert(sources.has(x) && Y.has(y));
    assert(neighbors(mat(x)).some(w=>key(w)===y));
  }
  for (const y of Y) {
    assert(usable(mat(y)));
    assert(neighbors(mat(y)).filter(plane).every(w=>Q.has(key(w))));
  }
  assert.equal(new Set(M.values()).size,M.size);
  const result={off:X.size,upperOff:U.size,competitors:Q.size,
                targets:Y.size,matched:M.size,complete:M.size===sources.size};
  if (savePairs) {
    result.input=[...X].map(mat); result.upper=[...U].map(mat);
    result.pairs=[...M].map(([y,x])=>{
      const mark=neighbors(mat(x)).findIndex(w=>key(w)===y);
      assert(mark>=0);
      return [mat(x),mark,mat(y)];
    });
  }
  return result;
}
