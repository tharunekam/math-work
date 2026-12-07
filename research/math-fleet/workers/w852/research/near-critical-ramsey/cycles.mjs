// Unordered fitting errors for unit-weight cycles, with independent oriented entries.
function assert(condition, detail) {
  if (!condition) throw Error(detail);
}
function adjacent(n, i, j) {
  return (i + 1) % n === j || (j + 1) % n === i;
}
function rows(n, entry) {
  return Array.from({length:n}, (_,i) => Array.from({length:n}, (_,j) => entry(i,j)));
}
function rank(input, p) {
  const a = input.map(row => row.map(x => (x % p + p) % p));
  let k = 0;
  for (let col = 0; col < a.length; ++col) {
    let pivot = k;
    while (pivot < a.length && a[pivot][col] === 0) ++pivot;
    if (pivot === a.length) continue;
    [a[k], a[pivot]] = [a[pivot], a[k]];
    let inv = 1;
    while (inv * a[k][col] % p !== 1) ++inv;
    for (let i = k+1; i < a.length; ++i) {
      const t = a[i][col] * inv % p;
      if (!t) continue;
      for (let j = col; j < a.length; ++j) a[i][j] = (a[i][j] - t*a[k][j] + p*p) % p;
    }
    ++k;
  }
  return k;
}
function errors(a, p) {
  const n = a.length, pairs = [];
  for (let i = 0; i < n; ++i) for (let j = i+1; j < n; ++j) {
    const want = Number(adjacent(n,i,j));
    if ((a[i][j]-want)%p || (a[j][i]-want)%p) pairs.push([i,j]);
  }
  return pairs;
}
// Split the clean edge from the final vertex to 0, keeping cyclic order.
function subdivide(a) {
  const n = a.length;
  assert(a[n-1][0] === 1 && a[0][n-1] === 1, 'unclean edge');
  const v = i => Number(i === 0 || i === n-1);
  return rows(n+1, (i,j) => {
    if (i === n && j === n) return -1;
    if (i === n) return v(j);
    if (j === n) return v(i);
    return a[i][j] - v(i)*v(j);
  });
}
function checkShiftedMinor(n, deleted) {
  // The (rows,columns) are successive overlapping windows in a path component.
  const path = Array.from({length:n-1},(_,j) => (deleted+1+j)%n);
  for (let i = 0; i+1 < path.length; ++i) {
    assert(adjacent(n,path[i],path[i+1]), 'pivot must be a unit');
    for (let j = i+1; j+1 < path.length; ++j)
      assert(path[i] !== path[j+1] && !adjacent(n,path[i],path[j+1]), 'forced upper zero');
  }
}
function verify() {
  const out = {pivot_minors:0,constructed_matrix_ranks:0,two_error_ranks:0,
               all_single_pair_assignments:0,all_vertex_covers:0};
  for (let n=3; n<=128; ++n) for (let v=0; v<n; ++v) {
    checkShiftedMinor(n,v); ++out.pivot_minors;
  }
  for (const first of [3,4]) {
    let a = rows(first,()=>1);
    for (let n=first; n<=64; ++n) {
      for (const p of [2,3,5,7,11,17,31]) {
        assert(rank(a,p) === n-first+1,'unexpected subdivided rank');
        const e = errors(a,p);
        assert(e.length === (first === 4 ? 2 : 0),'wrong error count');
        if (first===4) { assert(new Set(e.flat()).size===4,'errors touch'); ++out.two_error_ranks; }
        ++out.constructed_matrix_ranks;
      }
      a = subdivide(a);
    }
  }
  for (let n=4; n<=7; ++n) for (const p of [2,3]) {
    const a = rows(n,(i,j)=>Number(adjacent(n,i,j)));
    for (let mask=0; mask<p**n; ++mask) {
      let z=mask; for (let i=0;i<n;++i) { a[i][i]=z%p; z=Math.floor(z/p); }
      for (let i=0;i<n;++i) for (let j=i+1;j<n;++j) {
        for (let x=0;x<p;++x) for (let y=0;y<p;++y) {
          a[i][j]=x; a[j][i]=y;
          assert(rank(a,p)>=n-2,'one-pair counterexample');
          ++out.all_single_pair_assignments;
        }
        a[i][j]=a[j][i]=Number(adjacent(n,i,j));
      }
    }
  }
  // Every nonempty proper cover leaves the asserted number and sizes of paths.
  for (let n=3;n<=16;++n) for (let mask=1;mask<(1<<n)-1;++mask) {
    const kept=i=>(mask&(1<<i))===0;
    const lengths=[];
    for (let v=0;v<n;++v) if (kept(v) && !kept((v+n-1)%n)) {
      let len=1; while (kept((v+len)%n)) ++len; lengths.push(len);
    }
    const count=Array.from({length:n},(_,v)=>Number(kept(v))).reduce((a,b)=>a+b,0);
    assert(lengths.reduce((a,b)=>a+b,0)===count && lengths.length<=n-count,'bad cover decomposition');
    ++out.all_vertex_covers;
  }
  return out;
}
console.log(JSON.stringify(verify(),null,2));
