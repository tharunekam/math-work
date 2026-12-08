function checkOriginalGeometry() {
  const counts = { residue_partitions: 0, verified_interval_sites: 0, checked_true_interior_seeds: 0,
    checked_child_sites: 0, physical_model_points: 0, checked_chart_assignments: 0,
    checked_exact_corners: 0, total_original_corner_marks: 0 };
  const assert = (ok, label) => { if (!ok) throw new Error(label); };
  const mod = (value, p) => ((value % p) + p) % p;
  let state = 374913061;
  const random = (p) => { state = (Math.imul(1664525, state) + 1013904223) >>> 0; return state % p; };
  for (let H = 1; H <= 140; H++) {
    for (let q = 1; q <= Math.min(12, H); q++) {
      for (let L = 1; q*L <= H; L++) {
        const owned = new Uint8Array(H);
        for (let e = 0; e < q; e++) {
          const size = Math.floor(H/q) + Number(e < H%q);
          const num = Math.floor(size/L);
          assert(num > 0, 'ordinary chain requires a full block');
          for (let b = 0; b < num; b++) {
            const span = L + (b + 1 === num ? size % L : 0);
            assert(L <= span && span < 2*L, 'ordinary block width');
            for (let j = 0; j < span; j++) {
              const x = e + q*(b*L+j);
              assert(x < H && owned[x] === 0, 'ordinary disjointness');
              owned[x] = 1;
            }
          }
        }
        assert(owned.every(x => x === 1), 'ordinary coverage');
        counts.residue_partitions++;
        counts.verified_interval_sites += H;
      }
    }
  }
  for (const p of [5,7,11,17,23,31,43]) {
    for (let q = 1; q <= Math.min(p-1,8); q++) for (let L = 1; L <= 8; L++) {
      const R = q*(L-1);
      for (let K = 1; K <= p; K++) for (let a = 0; a < p; a++) for (let j0 = 0; j0 < L; j0++) {
        const root = mod(a+j0*q,p);
        if (R > root || root+R >= K) continue;
        const start = root-j0*q;
        assert(start >= 0 && mod(start,p) === a,'single ordinary intercept');
        for (let j=0; j<L; j++) {
          assert(start+j*q < K && start+j*q === mod(a+j*q,p),'whole retained child lifts');
          counts.checked_child_sites++;
        }
        counts.checked_true_interior_seeds++;
      }
    }
  }
  const evaluate = (c,x,p) => {
    let acc = 0;
    for (let mask=0;mask<c.length;mask++) {
      let val = c[mask]; for (let i=0;i<x.length;i++) if (mask & (1<<i)) val = mod(val*x[i],p);
      acc=mod(acc+val,p);
    }
    return acc;
  };
  const transport = (c,a,b,p) => {
    const out = Array(c.length).fill(0);
    for (let S=0;S<c.length;S++) for (let T=S;;T=(T-1)&S) {
      let v=c[S];
      for (let i=0;i<a.length;i++) if (S & (1<<i))
        v=mod(v*((T & (1<<i)) ? b[i] : a[i]),p);
      out[T]=mod(out[T]+v,p);
      if (!T) break;
    }
    return out;
  };
  const inv = (a,p) => { for(let x=1;x<p;x++) if(mod(a*x,p)===1) return x; throw new Error('non-unit'); };
  for(const p of [5,7,11,17,31]) for(let n=1;n<=5;n++) for(let trial=0;trial<5;trial++) {
    const a=Array.from({length:n},()=>random(p)), q=Array.from({length:n},()=>1+random(p-1));
    const coefficients=Array.from({length:3},()=>Array.from({length:1<<n},()=>random(p)));
    const b=q.map(v=>inv(v,p)), d=a.map((w,i)=>mod(-w*b[i],p));
    const physical=coefficients.map(c=>transport(c,d,b,p));
    for(let u=0;u<180;u++) {
      const j=Array.from({length:n},()=>random(p)), x=j.map((v,i)=>mod(a[i]+q[i]*v,p));
      for(let h=0;h<3;h++) assert(evaluate(physical[h],x,p)===evaluate(coefficients[h],j,p),'physical coefficient table');
      counts.physical_model_points++;
      counts.checked_chart_assignments+=3;
    }
  }
  for(let n=1;n<=4;n++) for(let K=1;K<=4;K++) for(let trial=0;trial<15;trial++) {
    const len=Array.from({length:n},()=>K+random(K+1)), shape=len.reduce((a,b)=>a*b,1);
    const marked=new Uint8Array(shape);
    for(let x=0;x<shape;x++) marked[x]=Number(random(11)<3);
    const marks=marked.reduce((a,b)=>a+b,0);
    const fiber=(j)=>j.reduce((a,b,i)=>a*len[i]+b,0);
    let best=0;
    for(let corner=0;corner<(1<<n);corner++) {
      let covered=0;
      for(let t=0;t<K**n;t++) {
        let w=t; const j=Array(n);
        for(let i=n-1;i>=0;i--) { j[i]=w%K + ((corner&(1<<i)) ? len[i]-K : 0); w=Math.floor(w/K); }
        covered+=marked[fiber(j)];
      }
      best=Math.max(best,covered); counts.checked_exact_corners++;
    }
    assert(marks <= (1<<n)*best,'selected corner keeps actual marks');
    counts.total_original_corner_marks+=marks;
  }
  return { finite_geometry_cases: counts, native_lean: false };
}

console.log(JSON.stringify(checkOriginalGeometry(), null, 2));
