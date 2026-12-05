// Exact independent replay of the reflected-gap and integer-interval claims.
// Run with node verify_elementary_singer.mjs.
function replay() {
  function check(M, marks) {
    const k = marks.length;
    const g = marks.map((x,i) => (marks[(i+1)%k] - x + M) % M);
    const G = Math.max(...g);
    const f = g.map(x => G+1-x);
    const sum = a => a.reduce((x,y) => x+y,0);
    if (new Set(g).size !== k || sum(g) !== M || new Set(f).size !== k ||
        Math.min(...f) < 1 || 2*sum(f) < k*(k+1) ||
        k*(k+1)+2*M > 2*k*(G+1)) throw Error("reflected spacing");
    return G;
  }
  let cyclicSidonSets = 0;
  for (let M = 2; M <= 30; M++) {
    function visit(A, used) {
      if (A.length > 1) { check(M,A); cyclicSidonSets++; }
      for (let b = A[A.length-1]+1; b < M; b++) {
        const next = new Set(used);
        for (const a of A) {
          const d = b-a;
          if (next.has(d) || next.has(M-d) || d === M-d) break;
          next.add(d); next.add(M-d);
        }
        if (next.size === used.size + 2*A.length) visit([...A,b],next);
      }
    }
    visit([0],new Set());
  }
  function lin(a,b,p,c) {
    let result=0, place=1;
    while (a || b) {
      result += ((a%p+c*(b%p))%p+p)%p*place;
      a=Math.floor(a/p); b=Math.floor(b/p); place*=p;
    }
    return result;
  }
  function field(p,e) {
    const size=p**e;
    for (let low=1; low<size; low++) {
      if (low%p === 0) continue;
      const power=[], logs=new Map();
      let x=1;
      while (x && !logs.has(x)) {
        logs.set(x,power.length); power.push(x);
        const shifted=p*x;
        x=lin(shifted%size,low,p,-Math.floor(shifted/size));
      }
      if (x===1 && power.length===size-1) return {low,power,logs};
    }
    throw Error("no primitive field modulus");
  }
  const rows=[];
  for (const [p,e] of [[2,1],[3,1],[2,2],[5,1],[7,1],[2,3],[3,2],[11,1],[13,1],[2,4]]) {
    const q=p**e, M=q*q+q+1;
    const {low,power,logs}=field(p,3*e);
    const base=[0,...Array.from({length:q-1},(_,j)=>power[j*M])];
    const marks=[0,...base.map(a=>logs.get(lin(p,a,p,-1))%M)].sort((a,b)=>a-b);
    const diffs=new Set();
    for (const a of marks) for (const b of marks) if (a!==b) diffs.add((a-b+M)%M);
    if (new Set(marks).size!==q+1 || diffs.has(0) || diffs.size!==M-1) throw Error("Singer differences");
    const G=check(M,marks);
    const end=marks.find(a=>marks.includes((a-G+M)%M));
    const cut=marks.map(a=>(a-end+M)%M+1).sort((a,b)=>a-b);
    const bound=q*q-Math.floor(q/2)+1;
    const sums=new Set();
    for (let i=0;i<cut.length;i++) for (let j=i;j<cut.length;j++) sums.add(cut[i]+cut[j]);
    if (!(3*q<2*G) || cut[0]!==1 || cut[q]!==M-G+1 || cut[q]>bound ||
        sums.size!==(q+1)*(q+2)/2) throw Error("cropped integer ruler");
    rows.push({q,modulus:M,primitivePolynomialLow:low,gap:G,actualInterval:cut[q],bound});
  }
  return {cyclicSidonSetsContainingZero:cyclicSidonSets, maximumExhaustiveModulus:30, rows};
}

console.log(JSON.stringify(replay(),null,2));
