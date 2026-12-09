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
function verifyFiniteMatrices() {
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


// Trusted forcing can use only correct unit edges as pivots. A potentially
// nonzero error in either direction counts as a neighbor. Indices use n<=30.
function force(n, edges, mask, seeds) {
  const all=(1<<n)-1, possible=Array(n).fill(0), trusted=Array(n).fill(0);
  for (const [i,j] of edges) {
    possible[i]|=1<<j; possible[j]|=1<<i;
    trusted[i]|=1<<j; trusted[j]|=1<<i;
  }
  for (const [i,j] of mask) {
    possible[i]|=1<<j; possible[j]|=1<<i;
    trusted[i]&=~(1<<j); trusted[j]&=~(1<<i);
  }
  let known=seeds;
  const order=[];
  for(let i=0;i<n;++i) if(seeds&(1<<i)) order.push(i);
  while(known!==all) {
    let newBit=0;
    for(let i=0;i<n;++i) if(known&(1<<i)) {
      const unk=possible[i]&~known;
      if(unk && !(unk&(unk-1)) && (trusted[i]&unk)) { newBit=unk; break; }
    }
    if(!newBit) break;
    known|=newBit; order.push(31-Math.clz32(newBit));
  }
  return known===all?order:null;
}
function crossing([i,j],[k,l]) { return i<k && k<j && j<l || k<i && i<l && l<j; }
function subsets(items,k,visit,acc=[],at=0) {
  if(!k) {visit(acc); return;}
  for(let i=at;i<=items.length-k;++i) {
    acc.push(items[i]); subsets(items,k-1,visit,acc,i+1); acc.pop();
  }
}
function verifyForcing() {
  const out={exhaustive_masks:0,exceptions_two:0,exceptions_three:0,
    noncrossing_certificates:0,lifted_forcing_orders:0,four_seed_ladders:0,
    six_vertex_subdivision_ranks:0};
  for(let n=4;n<=9;++n) {
    const cycle=Array.from({length:n},(_,i)=>[i,(i+1)%n]);
    const pairs=[];for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)pairs.push([i,j]);
    const initial=new Map();
    for(let t=2;t<=4;++t)subsets(pairs,t,mask=>{
      ++out.exhaustive_masks;
      let bad=null;
      for(let i=0;!bad&&i<t;++i)for(let j=i+1;j<t;++j)
        if(!crossing(mask[i],mask[j])) {bad=[mask[i],mask[j]];break;}
      if(bad) {
        const key=JSON.stringify(bad);
        let seeds=initial.get(key);
        if(seeds===undefined) {
          for(const [i,j] of pairs)if(force(n,cycle,bad,(1<<i)|(1<<j))) {
            seeds=(1<<i)|(1<<j);break;
          }
          assert(seeds!==undefined,'two noncrossing defects require more than two seeds');
          initial.set(key,seeds);
        }
        const errors=bad.slice();
        let ord=force(n,cycle,errors,seeds);
        for(const e of mask) if(!errors.includes(e)) {
          const later=ord.indexOf(e[0])>ord.indexOf(e[1])?e[0]:e[1];
          seeds|=1<<later; errors.push(e);
          ord=force(n,cycle,errors,seeds);
          assert(ord,'failed to lift trusted forcing'); ++out.lifted_forcing_orders;
        }
        ++out.noncrossing_certificates;
      } else {
        if(t===2)++out.exceptions_two;
        if(t===3)++out.exceptions_three;
        if(t>=4) {
          const ep=mask.flat().sort((x,y)=>x-y),a=ep[0],b=ep[t];
          assert(force(n,cycle,mask,(1<<a)|(1<<((a+1)%n))|(1<<b)|(1<<((b+1)%n))),'ladder seeds');
          ++out.four_seed_ladders;
        }
      }
    });
  }
  // Check every mutually crossing matching on each choice of endpoints in C12,
  // including unequal subdivisions and up to six chords.
  const n=12,cycle=Array.from({length:n},(_,i)=>[i,(i+1)%n]);
  for(let t=2;t<=6;++t)subsets(Array.from({length:n},(_,i)=>i),2*t,ends=>{
    const err=Array.from({length:t},(_,i)=>[ends[i],ends[t+i]]);
    const [a,b]=err[0];
    assert(force(n,cycle,err,(1<<a)|(1<<((a+1)%n))|(1<<b)|(1<<((b+1)%n))),'unequal ladder arcs');
    ++out.four_seed_ladders;
  });
  let a=rows(6,(i,j)=>Number((i+j)%2===1));
  for(let n=6;n<=64;++n) {
    for(const p of [2,3,5,7,11,17,31]) {
      const e=errors(a,p);
      assert(rank(a,p)===n-4 && e.length===3 && e.every((f,i)=>e.slice(i+1).every(g=>crossing(f,g))),'three-chord witness');
      ++out.six_vertex_subdivision_ranks;
    }
    a=subdivide(a);
  }
  return out;
}
function verifyForest() {
  const out={directed_matrices:0,forest_matrix_pairs:0,attaining_ranks:0};
  for(const [n,p] of [[2,2],[3,2],[4,2],[2,3],[3,3],[2,5]]) {
    for(let code=0;code<p**(n*n);++code) {
      const a=rows(n,(i,j)=>Math.floor(code/p**(i*n+j))%p),r=rank(a,p);
      ++out.directed_matrices;
      for(let mask=0;mask<1<<(n-1);++mask) {
        const edge=(i,j)=>Number(j===i+1 && ((mask>>i)&1)!==0);
        const seeds=new Set([0]);for(let j=1;j<n;++j)if(!edge(j-1,j))seeds.add(j);
        let errors=0;const marked=new Set(seeds);
        for(let i=0;i<n;++i)for(let j=i+1;j<n;++j) {
          const want=edge(i,j);if(a[i][j]!==want||a[j][i]!==want)++errors;
          if(a[i][j]!==want)marked.add(j);
        }
        assert(r+seeds.size+errors>=n && r+marked.size>=n,'forest rank lower bounds');
        ++out.forest_matrix_pairs;
      }
    }
  }
  for(let n=1;n<=12;++n)for(let mask=0;mask<1<<(n-1);++mask) {
    const edges=[];for(let i=0;i<n-1;++i)if((mask>>i)&1)edges.push(i);
    for(let cuts=0;cuts<=edges.length;++cuts) {
      const a=rows(n,()=>0);
      for(const i of edges.slice(cuts)) {
        --a[i][i];--a[i+1][i+1];a[i][i+1]=a[i+1][i]=1;
      }
      for(const p of [2,3,5]) {
        assert(rank(a,p)===edges.length-cuts,'forest upper construction');++out.attaining_ranks;
      }
    }
  }
  return out;
}
function verifySchur() {
  const receipt={exhaustive_matrices_and_vectors:0,sampled_large_cases:0,kernel_vectors:0};
  function check(p,n,A,b,c,allVectors) {
    const block=rows(n+1,(i,j)=>i===n&&j===n?-1:i===n?c[j]:j===n?b[i]:A[i][j]-b[i]*c[j]);
    assert(rank(block,p)===rank(A,p)+1,'Schur rank');
    if(!allVectors)return;
    const dot=(u,v)=>u.reduce((s,z,i)=>s+z*v[i],0);
    for(let code=0;code<p**n;++code) {
      const x=Array.from({length:n},(_,i)=>Math.floor(code/p**i)%p);
      const old=A.every(row=>dot(row,x)%p===0),cx=dot(c,x)%p;
      for(let t=0;t<p;++t) {
        const ext=block.every(row=>dot(row,x.concat(t))%p===0);
        assert(ext===(old&&t===cx),'Schur kernel reconstruction');++receipt.kernel_vectors;
      }
    }
  }
  for(const [n,p] of [[1,2],[1,3],[1,5],[1,7],[2,2],[2,3],[3,2]]) {
    const total=p**(n*n+2*n);
    for(let z=0;z<total;++z) {
      const val=i=>Math.floor(z/p**i)%p;
      const A=rows(n,(i,j)=>val(i*n+j));
      check(p,n,A,A.map((_,i)=>val(n*n+i)),A.map((_,i)=>val(n*n+n+i)),n<=2);
    }
    receipt.exhaustive_matrices_and_vectors+=total;
  }
  let state=112131;const rand=p=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%p;};
  for(const p of [2,3,5,7,11,31])for(const n of [3,5,8,11])for(let i=0;i<100;++i) {
    const A=rows(n,()=>rand(p));check(p,n,A,A.map(()=>rand(p)),A.map(()=>rand(p)),false);
    ++receipt.sampled_large_cases;
  }
  return receipt;
}
function verifyPadding() {
  const out={error_supports:0,directed_field_matrices:0,protected_identity_minors:0};
  for(const [n,s,t] of [[2,1,0],[2,2,1],[3,1,2],[3,2,2],[2,1,3]]) {
    const size=2*t+2,total=n+s*size;
    const group=i=>i<n?-1:Math.floor((i-n)/size);
    const possible=[];
    for(let i=0;i<total;++i)for(let j=i+1;j<total;++j)possible.push([i,j]);
    for(let e=0;e<=t;++e) subsets(possible,e,mask=>{
      const spanned=new Set(mask.flat());
      const a=[],b=[];
      for(let g=0;g<s;++g) {
        const clean=Array.from({length:size},(_,i)=>n+g*size+i).filter(i=>!spanned.has(i));
        assert(clean.length>=2,'lost clique witnesses');a.push(clean[0]);b.push(clean[1]);
      }
      ++out.error_supports;
      for(const p of [2,3,5]) {
        const M=rows(total,(i,j)=>{
          if(i===j)return (2*i+1)%p;
          if(i<n&&j<n)return (i*7+j+3)%p;
          return Number(i>=n&&j>=n&&group(i)===group(j));
        });
        for(const [i,j] of mask) {M[i][j]=(M[i][j]+1)%p;M[j][i]=(M[j][i]+2)%p;}
        const old=Array.from({length:n},(_,i)=>i),I=old.concat(a),J=old.concat(b);
        const sub=rows(n+s,(i,j)=>M[I[i]][J[j]]),oldRank=rank(rows(n,(i,j)=>M[i][j]),p);
        for(let i=0;i<n+s;++i)for(let j=0;j<n+s;++j)
          if(i>=n || j>=n)assert(sub[i][j]===Number(i===j),'protected identity minor');
        assert(rank(sub,p)===oldRank+s && rank(M,p)>=oldRank+s,'failed rank padding');
        ++out.directed_field_matrices;++out.protected_identity_minors;
      }
    });
  }
  return out;
}

console.log(JSON.stringify(({matrix:verifyFiniteMatrices(),forcing:verifyForcing(),forest:verifyForest(),schur:verifySchur(),padding:verifyPadding()}),null,2));
