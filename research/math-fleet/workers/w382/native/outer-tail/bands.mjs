/** Count all ways to join a fixed free outer mask to a near mask of a specified size on 45 sites. */
export function outerMasks(size) {
  const words = [];
  for (let w = 2**size-1; w < 2**23;) {
    let valid = true;
    for (let d=1; 3*d < 23; d++) {
      if (w & (w>>>d) & (w>>>(2*d)) & (w>>>(3*d))) { valid=false; break; }
    }
    if (valid) words.push(w);
    if (!size) break;
    const low = w & -w, next = w+low;
    w = next + Math.floor(((next^w)/low)/4);
  }
  return words;
}

export function enumerateBand(tails, required, onWord) {
  const full = 2**22-1, crossings = [];
  for (let a=0; a<45; a++) for (let d=1; a+3*d<45; d++) {
    let near=0, far=0;
    for (let j=0; j<4; j++) {
      const p=a+j*d;
      if (p<22) near+=2**p; else far+=2**(p-22);
    }
    if (near) crossings.push([near,far]);
  }
  const byNear = new Uint32Array(2**22), byTail = [];
  function pop(n) { let k=0; for (;n;n&=n-1) k++; return k; }
  for (const tail of tails) {
    let forbidden=0;
    const active=[];
    for (const [near,far] of crossings) if ((tail&far)===far) {
      if (!(near&(near-1))) forbidden|=near; else active.push(near);
    }
    const rules=Array.from({length:22},()=>[]);
    for (const edge of new Set(active)) if (!(edge&forbidden)) {
      const last=31-Math.clz32(edge);
      rules[last].push(edge^(2**last));
    }
    let count=0, nodes=0;
    function visit(near, available, needed) {
      nodes++;
      if (!needed) {
        byNear[near]++;
        count++;
        if (onWord) onWord(near,tail);
        return;
      }
      for (let a=available; pop(a)>=needed; a&=a-1) {
        const bit=a&-a, index=31-Math.clz32(bit);
        if (!rules[index].some(edge=>(edge&near)===edge)) visit(near|bit,a^bit,needed-1);
      }
    }
    visit(0,full^forbidden,required);
    byTail.push({tail,count,nodes});
  }
  return {byNear,byTail};
}
