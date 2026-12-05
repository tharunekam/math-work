// Exhaust all partial gap arrays whose represented marks lie in [0,H].
// Their values beyond H are necessarily zero, so every compatibility test is finite.
function endpointCode(marks, H) {
  const b = Array(H+1).fill(0);
  for (let j = 1; j < marks.length; j++) {
    for (let i = 0; i < j; i++) {
      const d = marks[j]-marks[i];
      if (b[d] !== 0) return null;
      b[d] = marks[i]+1;
    }
  }
  return b;
}

function sumSidon(marks) {
  const sums = new Set();
  for (let j = 0; j < marks.length; j++) {
    for (let i = 0; i <= j; i++) {
      const s = marks[i]+marks[j];
      if (sums.has(s)) return false;
      sums.add(s);
    }
  }
  return true;
}

function check(H) {
  const correct = new Set();
  let sidonSubsets = 0;
  for (let mask = 0; mask < 2**(H+1); mask++) {
    const marks = Array.from({length:H+1}, (_,i) => i).filter(i => mask & (1<<i));
    const code = endpointCode(marks, H);
    if ((code !== null) !== sumSidon(marks)) throw Error("difference/sum disagreement");
    if (code !== null) {sidonSubsets++; correct.add(code.join(","));}
  }
  let arrays = 0, compatible = 0;
  const b = Array(H+1).fill(0);
  function test() {
    arrays++;
    const cells = [];
    for (let i=1; i<=H; i++) if (b[i]>0) cells.push([b[i], b[i]+i]);
    let valid = true;
    for (const p of cells) for (const q of cells) {
      for (const x of p) for (const y of q) if (x<y && b[y-x]!==x) valid=false;
    }
    const key = b.join(",");
    if (valid !== correct.has(key)) throw Error("compatibility disagreement");
    if (valid) {
      compatible++;
      const recovered = [...new Set(cells.flat().map(x=>x-1))].sort((a,b)=>a-b);
      if (!sumSidon(recovered) || endpointCode(recovered,H).join(",")!==key)
        throw Error("failed recovery");
    }
  }
  function walk(i) {
    if (i===H+1) {test(); return;}
    for (let x=0; x<=H+1-i; x++) {b[i]=x; walk(i+1);}
  }
  walk(1);
  if (compatible!==correct.size || compatible!==sidonSubsets-(H+1))
    throw Error("unexplained array");
  return {H, arrays, compatible, sidonSubsets};
}
function replay() {return Array.from({length:9}, (_,i)=>check(i));}

console.log(JSON.stringify(replay(),null,2));
