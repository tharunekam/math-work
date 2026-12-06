'use strict';

// Run with node degree_sampling_and_face_overlap_checks.js.
const checks = {};
function assert(ok, key) {
  if (!ok) throw new Error(key);
  checks[key] = (checks[key] || 0) + 1;
}
function pop(x) {
  let k = 0;
  while (x) { x &= x - 1; ++k; }
  return k;
}
function permutations(n) {
  if (!n) return [[]];
  return permutations(n-1).flatMap(p =>
    Array.from({length:n},(_,i)=>p.slice(0,i).concat(n-1,p.slice(i))));
}
function permute(x,p) {
  let y=0;
  for(let i=0;i<p.length;++i) if(x & (1<<i)) y|=1<<p[i];
  return y;
}
function pairs(m,n) {
  const r=[];
  for(let i=0;i<n;++i) for(let j=i+1;j<n;++j)
    if((m & ((1<<i)|(1<<j)))===((1<<i)|(1<<j))) r.push((1<<i)|(1<<j));
  return r;
}
function digits(x,n,base) {
  return Array.from({length:n},()=>{const a=x%base;x=Math.floor(x/base);return a;});
}
function facts(n) {let f=1;for(let i=1;i<=n;++i) f*=i; return f;}
function sampleProjection() {
  for(let n=1;n<=6;++n) {
    const subsets=Array.from({length:n+1},()=>[]);
    for(let x=0;x<2**n;++x) subsets[pop(x)].push(x);
    for(let code=0;code<3**n;++code) {
      const w=digits(code,n,3);
      for(let d=0;d<=n;++d) {
        const slice=subsets[d];
        let sum=0;
        for(const x of slice) {
          let prod=1;
          for(let i=0;i<n;++i) if(x & (1<<i)) prod*=1+w[i];
          sum+=prod;
        }
        const rhs=w.reduce((acc,v)=>acc*(n+d*v),slice.length);
        assert(sum*n**n<=rhs,'fixed_population_product');
      }
    }
    const pp=permutations(n);
    for(let code=0;code<Math.min(40,3**n);++code) {
      const z=digits((code*47+3)%(3**n),n,3);
      const u=Array.from({length:n},(_,i)=>(code+5*i)%7-3);
      const total=z.reduce((a,b)=>a+b,0), us=u.reduce((a,b)=>a+b,0);
      let first=0,second=0;
      for(const p of pp) {
        const v=u.reduce((a,b,i)=>a+b*z[p[i]],0);
        const layer=[1,2].reduce((a,t)=>a+u.reduce((b,c,i)=>b+c*Number(z[p[i]]>=t),0),0);
        assert(v===layer,'fractional_layer_cake');
        const centered=n*v-us*total; first+=centered;second+=centered*centered;
      }
      assert(first===0,'permutation_mean');
      if(n>1) {
        const sz=z.reduce((a,b)=>a+(n*b-total)**2,0);
        const su=u.reduce((a,b)=>a+(n*b-us)**2,0);
        assert(second*n*n*(n-1)===pp.length*sz*su,'permutation_projection_variance');
      }
    }
  }
}
function faceSeparation() {
  for(let n=2;n<=5;++n) {
    const N=2**n, all=N-1, pp=permutations(n), aa=pairs(all,n);
    for(const p of pp) {
      const image=Array.from({length:N},(_,x)=>x^permute(x,p));
      const values=new Set(image);
      const rank=Math.log2(values.size);
      let support=0, cycles=0;const seen=new Set();
      for(let i=0;i<n;++i) if(p[i]!==i) {
        support|=1<<i;
        if(!seen.has(i)) {++cycles;for(let j=i;!seen.has(j);j=p[j]) seen.add(j);}
      }
      assert(rank===pop(support)-cycles,'direction_rank_formula');
      assert(2*rank>=pop(support),'direction_rank_moved_labels');
      for(const A of aa) {
        const B=permute(A,p),U=A|B;
        for(let b=0;b<N;++b) {
          let count=0;
          for(let x=0;x<N;++x) {
            const y=permute(x,p)^b;
            const hit=((x^y)&~U)===0;
            const a0=A & -A,b0=B & -B;
            const actual=[x,x^a0,x^(A^a0),x^A].some(
              v=>v===y||v===(y^b0)||v===(y^(B^b0))||v===(y^B));
            assert(hit===actual,'affine_intersection_identity');
            if(hit) ++count;
            if(hit && !(A&support))
              assert(A===B && ((x^y)&~A)===0,'fixed_labels_identical_or_disjoint');
          }
          assert(count*values.size<=N*2**pop(U),'affine_hit_rank_bound');
        }
      }
    }
  }
}
function forestTests() {
  const n=6,N=2**n, pp=permutations(n);
  for(let trial=0;trial<300;++trial) {
    const maps=Array.from({length:6},(_,j)=>pp[(trial*(j+1)*19+j*71)%pp.length].slice());
    if(trial%2===0) {
      maps[1]=maps[0].slice();[maps[1][0],maps[1][1]]=[maps[1][1],maps[1][0]];
      maps[2]=maps[1].slice();[maps[2][1],maps[2][2]]=[maps[2][2],maps[2][1]];
    }
    const parent=maps.map((_,i)=>i);
    const root=i=>parent[i]===i?i:root(parent[i]);
    const K=2;let J=N-1, forest=0;
    for(let i=0;i<maps.length;++i) for(let k=i+1;k<maps.length;++k) {
      let diff=0;for(let h=0;h<n;++h) if(maps[i][h]!==maps[k][h]) diff|=1<<h;
      if(pop(diff)<=K&&root(i)!==root(k)) {
        parent[root(i)]=root(k);J&=~diff;++forest;
      }
    }
    assert(n-pop(J)<=K*forest,'forest_lost_labels');
    for(let i=0;i<maps.length;++i) for(let k=i+1;k<maps.length;++k)
      if(root(i)===root(k)) for(const A of pairs(J,n))
        assert(permute(A,maps[i])===permute(A,maps[k]),'forest_common_labels');
  }
}
function makeCube(n) {
  const N=2**n, edges=[],edge=new Map();
  for(let i=0;i<n;++i) for(let x=0;x<N;++x) if(!(x&(1<<i))) {
    edge.set(x+':'+i,edges.length);edges.push({i,x,y:x^(1<<i)});
  }
  const get=(x,i)=>edge.get((x&~(1<<i))+':'+i);
  const faces=[];
  for(let i=0;i<n;++i) for(let j=i+1;j<n;++j) for(let x=0;x<N;++x)
    if(!(x&((1<<i)|(1<<j)))) {
      const vi=x^(1<<i),vj=x^(1<<j),end=vi^(1<<j);
      faces.push({i,j,vs:[x,vi,end,vj],es:[get(x,i),get(vi,j),get(vj,i),get(x,j)]});
    }
  return {edges,faces};
}
function faceWitnesses() {
  for(const n of [2,3,4]) {
    const {edges,faces}=makeCube(n);
    const ref=edges.map(({x,i})=>pop(x & ((1<<i)-1))%2);
    const limit=faces.length;
    for(let a=0;a<limit;++a) for(let b=0;b<limit;++b) for(let c=0;c<limit;++c) {
      const pulls=[a,b,c],distinct=[...new Set(pulls)];
      const bad=new Set();
      for(const i of distinct) for(const j of distinct) if(i<j&&faces[i].vs.some(x=>faces[j].vs.includes(x))) {
        bad.add(i);bad.add(j);
      }
      const gauge=Array.from({length:2**n},(_,x)=>(x+a+b+c)%2);
      const deleted=new Set();
      for(const i of distinct) {
        const {vs,es}=faces[i];
        if(bad.has(i)) {for(const e of es) deleted.add(e);continue;}
        gauge[vs[0]]=0;
        for(let l=0;l<3;++l) gauge[vs[l+1]]=gauge[vs[l]]^ref[es[l]]^Number(l===0);
        assert((ref[es[3]]^gauge[vs[0]]^gauge[vs[3]])===0,'isolated_gauge_consistency');
      }
      if(!bad.size) deleted.add(faces[a].es[0]);
      const take=e=>{const {x,y}=edges[e];return !deleted.has(e)&&(ref[e]^gauge[x]^gauge[y]);};
      const total=pulls.reduce((s,i)=>s+faces[i].es.filter(take).length,0);
      assert(total<pulls.length,'physical_deficit_with_repeats');
      assert(deleted.size<=4*bad.size+1,'witness_deletion_count');
    }
  }
}
function degreeChecks() {
  const n=3,N=2**n,{edges,faces}=makeCube(n);
  let nonconstant=0,balanced=0;
  for(let H=0;H<2**edges.length;++H) {
    const counts=faces.map(f=>f.es.reduce((s,e)=>s+((H>>e)&1),0));
    if(counts.includes(4)) continue;
    const d=Array(N).fill(0),axis=Array(n).fill(0);
    for(let e=0;e<edges.length;++e) if(H&(1<<e)) {
      const {x,y,i}=edges[e];++d[x];++d[y];++axis[i];
    }
    const shore=Array.from({length:N},(_,x)=>x).filter(x=>pop(x)%2===1);
    if(axis.every(a=>a===N/4)) ++balanced;
    if(shore.some(x=>d[x]!==d[shore[0]])&&[1,2,3,4,5,6,7].some(h=>
      shore.every(x=>2*(d[x]+d[x^h])===pop(H)))) ++nonconstant;
    for(let J=0;J<N;++J) if(pop(J)>=2) {
      const selected=faces.map((f,i)=>[f,counts[i]]).filter(([f])=>(J&(1<<f.i))&&(J&(1<<f.j)));
      const s=selected.reduce((v,[,m])=>v+m,0),active=axis.reduce((v,h,i)=>v+((J>>i)&1)*h,0);
      assert(s*pop(J)*(N/2)===4*selected.length*active,'restricted_axis_face_average');
    }
  }
  assert(nonconstant>0,'nonconstant_antithetic_examples_exist');
  return {nonconstant_antithetic_odd_shore:nonconstant,directionally_balanced_Q3:balanced};
}

function orderedGaugeControls() {
  const summary={};
  for(const n of [2,3,4]) {
    const {edges,faces}=makeCube(n), N=2**n,G=2**N,D=Math.ceil(G/32), mask=G>=32?0xffffffff:(2**G-1);
    const edgeAbsent=edges.map(()=>new Uint32Array(D));
    const single=faces.map(()=>new Uint32Array(D));
    const ref=edges.map(({x,i})=>pop(x&((1<<i)-1))&1);
    for(let g=0;g<G;++g) {
      const values=edges.map(({x,y},i)=>ref[i]^((g>>x)&1)^((g>>y)&1));
      values.forEach((v,i)=>{if(!v) edgeAbsent[i][g>>>5]|=1<<(g&31);});
      faces.forEach(({es},f)=>{if(es.reduce((a,e)=>a+values[e],0)===1) single[f][g>>>5]|=1<<(g&31);});
    }
    function bitcount(x) { x>>>=0;let k=0;while(x){x=(x&(x-1))>>>0;++k;}return k;}
    let tested=0, admissible=0;
    function test(ids,signs) {
      ++tested;
      const bad=new Set();
      const axes=ids.map((f,j)=>signs&(1<<j)?[faces[f].j,faces[f].i]:[faces[f].i,faces[f].j]);
      for(let a=0;a<ids.length;++a) for(let b=0;b<a;++b) {
        if(axes[a][0]===axes[b][0]||axes[a][1]===axes[b][1]) continue;
        if(faces[ids[a]].vs.some(v=>faces[ids[b]].vs.includes(v))) {bad.add(ids[a]);bad.add(ids[b]);}
      }
      if(!bad.size) ++admissible;
      const U=new Set(ids.flatMap(f=>faces[f].vs));
      for(const {x,y,i} of edges){
        const touched=[];
        for(let k=0;k<n;++k) if(k!==i&&(U.has(x^(1<<k))||U.has(y^(1<<k)))) touched.push(k);
        assert(touched.length<=ids.length+bad.size+2,'transverse_neighborhood_budget');
        for(const a of ids) {
          const f=faces[a];
          if(!f.vs.includes(x)&&!f.vs.includes(y)){
            assert(touched.filter(k=>f.vs.includes(x^(1<<k))||f.vs.includes(y^(1<<k))).length<=1,
              'face_off_edge_has_one_neighbor_axis');
          }
        }
      }
      const clean=ids.filter(f=>!bad.has(f));
      const multiplicity=edges.map(()=>0);
      for(const i of clean) for(const e of faces[i].es) ++multiplicity[e];
      const heavy=edges.map((_,i)=>i).filter(i=>multiplicity[i]>=2);
      const active=new Set();
      for(const i of heavy) {
        const {x,y}=edges[i];assert(!active.has(x)&&!active.has(y),'ordered_heavy_matching');
        active.add(x);active.add(y);
      }
      const h=[0,0,0];
      for(const i of clean) {
        const f=faces[i];
        for(const x of f.vs) if(clean.some(j=>j!==i&&faces[j].vs.includes(x)))
          assert(active.has(x),'ordered_shared_vertex_heavy');
        const H=f.es.filter(e=>multiplicity[e]>=2);
        assert(H.length<=2,'ordered_at_most_two_heavy');++h[H.length];
      }
      const truths=[...heavy.map(e=>edgeAbsent[e]),...clean.map(f=>single[f])];
      let actual=0;
      for(let w=0;w<D;++w){
        let bits=mask;for(const arr of truths) bits&=arr[w];actual+=bitcount(bits);
      }
      assert(actual*2**(heavy.length+2*h[1]+h[0])===G*3**h[1],'exact_singleton_probability');
      assert(actual*2**clean.length>=G,'singletons_at_least_two_to_minus_squares');
    }
    if(n<4) {
      for(let code=0;code<3**faces.length;++code) {
        const pattern=digits(code,faces.length,3), ids=[];
        let sign=0;
        for(let i=0;i<faces.length;++i) if(pattern[i]){
          if(pattern[i]===2) sign|=1<<ids.length;ids.push(i);
        }
        test(ids,sign);
      }
    } else {
      for(let a=0;a<faces.length;++a) for(let b=a+1;b<faces.length;++b)
        for(let c=b+1;c<faces.length;++c) for(let s=0;s<8;++s) test([a,b,c],s);
      for(let t=0;t<1000;++t){
        const ids=[...new Set(Array.from({length:8},(_,i)=>(i*i*(t+1)+11*i+((t>>>1)^i))%faces.length))];
        test(ids,t);
      }
    }
    summary['Q'+n]={ordered_families:tested,with_no_bad_pairs:admissible};
  }
  return summary;
}
function momentBoundControls(){
  // Enumerate finite square-size histograms with mean exactly two.
  for(let m=1;m<=35;++m) for(let e=0;e<=m;++e) for(let a=0;a<=m;++a) {
    const b=m-3*e-2*a,c=2*e+a;
    if(b<0) continue;
    for(let j=1;j<8;++j) {
      // Evaluations at j/8, with the positive 8^3*m common denominator.
      const left=e*512+a*j*64+b*j*j*8+c*j*j*j;
      const max2=2*e*512+(m-3*e)*j*64+(m+e)*j*j*j;
      assert(2*left<=max2,'face_moment_vacancy_bound');
      assert(3*left<=m*(512+2*j**3),'face_moment_unconditional_chord');
    }
  }
}


function relativeDeficitChecks() {
  // Explicitly keep repeated physical edges in the conditional thinning average.
  for(let q=1;q<=6;++q) for(let code=0;code<3**q;++code) {
    const sites=digits(code,q,3), n=3;
    let total=0;
    for(let marks=0;marks<2**n;++marks) {
      const deleted=sites.reduce((a,s)=>a+((marks>>s)&1),0);
      total+=deleted*3**(n-pop(marks)); // each of the three mark probabilities is 1/4
    }
    assert(total*4===q*4**n,'repeated_mark_conditional_mean');
  }
  for(let q=1;q<=5;++q) for(let code=0;code<5**q;++code) {
    const out=digits(code,q,5),zeros=out.filter(v=>!v).length,total=out.reduce((a,b)=>a+b,0);
    for(let before=0;before<=3*q;++before) {
      assert(zeros+Math.max(0,total-before)>=q-before,'vacancy_repair_charge');
    }
  }
  const n=3,N=2**n,{faces}=makeCube(n), pp=permutations(n);
  const masks=faces.map(f=>f.vs.reduce((s,x)=>s|(1<<x),0));
  const actions=[];
  for(const p of pp) for(let b=0;b<N;++b) actions.push(faces.map(f=>
    f.vs.reduce((s,x)=>s|(1<<(permute(x,p)^b)),0)));
  for(const a of actions) for(const b of actions) {
    const supports=masks.map((x,j)=>x|a[j]|b[j]),colors=[];
    for(const S of supports) {
      let c=0;while(c<colors.length&&(colors[c]&S)) ++c;
      assert(c<=4*9*3,'test_coloring_bound');
      if(c===colors.length)colors.push(0);
      assert(!(colors[c]&S),'test_color_class_disjoint');
      colors[c]|=S;
    }
  }
}


function saturationControls() {
  for(let n=2;n<=5;++n) {
    const {edges,faces}=makeCube(n);
    for(const {vs,es} of faces) {
      const ref=es.map(e=>{const {x,i}=edges[e];return pop(x&((1<<i)-1))%2;});
      for(let side=0;side<4;++side) for(let a=0;a<2;++a) for(let b=0;b<2;++b) {
        if(ref[side]^a^b) continue;
        let wins=0;
        for(let t=0;t<4;++t) {
          const g=Array(4);g[side]=a;g[(side+1)%4]=b;g[(side+2)%4]=t&1;g[(side+3)%4]=t>>1;
          const v=ref.map((z,i)=>z^g[i]^g[(i+1)%4]);wins+=Number(v.reduce((u,w)=>u+w,0)===3);
        }
        assert(wins===1,'natural_three_detour_conditional_quarter');
      }
    }
  }
  // Four different auxiliary axes, one per base side; every prescribed site is private.
  for(let n=6;n<=7;++n) {
    const {edges,faces}=makeCube(n),dirs=Array.from({length:n},(_,i)=>i);
    for(const f of faces) for(let offset=0;offset<4;++offset) {
      const usable=dirs.filter(i=>i!==f.i&&i!==f.j), internal=new Set(),retained=new Set();
      const key=(x,y)=>Math.min(x,y)*2**n+Math.max(x,y);
      for(let i=0;i<4;++i) {
        const x=f.vs[i],y=f.vs[(i+1)%4],k=usable[(i+offset)%usable.length],u=x^(1<<k),v=y^(1<<k);
        assert(!internal.has(u)&&!internal.has(v)&&!f.vs.includes(u)&&!f.vs.includes(v),'private_side_lock_sites');
        internal.add(u);internal.add(v);
        for(const [a,b] of [[x,u],[u,v],[v,y]]) retained.add(key(a,b));
      }
      assert(retained.size===12&&internal.size===8,'four_side_locks');
      // A degree-two graph on this cycle has no four-cycle.
      const walk=Array.from(internal).concat(f.vs);
      assert(walk.every(x=>dirs.filter(i=>retained.has(key(x,x^(1<<i)))).length===2),'locked_piece_cycle_degrees');
      for(const i of [0,1,2,3]) {
        const x=f.vs[i],y=f.vs[(i+1)%4];
        assert(!retained.has(key(x,y))&&dirs.some(k=>retained.has(key(x,x^(1<<k)))&&
          retained.has(key(x^(1<<k),y^(1<<k)))&&retained.has(key(y,y^(1<<k)))),'saturation_stable_empty');
      }
    }
  }
  for(const n of [2,3]) {
    const {faces}=makeCube(n),m=faces.length;
    for(let q=1;q<=4;++q) for(let code=0;code<m**q;++code) {
      const F=digits(code,q,m);let B=0;const touched=new Set();
      for(let i=0;i<q;++i) for(let j=0;j<i;++j)
        if(F[i]!==F[j]&&faces[F[i]].vs.some(x=>faces[F[j]].vs.includes(x))) {
          ++B;touched.add(i);touched.add(j);
        }
      assert(touched.size<=2*B,'intersection_positions_with_repeats');
      if(4*B<q) assert(F.some((_,i)=>!touched.has(i)),'isolated_permanent_lock_exists');
    }
  }
}


function exteriorPathControls() {
  for(const n of [3,4,5]) {
    const {edges,faces}=makeCube(n), N=2**n, key=(x,y)=>Math.min(x,y)*N+Math.max(x,y);
    // Every side of every geometric face is tried as the suppressed direct edge.
    const paths=faces.flatMap(f=>f.es.map((e,j)=>{
      const {x,y}=edges[e],k=f.i===edges[e].i?f.j:f.i;
      return {x,y,u:x^(1<<k),v:y^(1<<k),e};
    }));
    for(let ix=0;ix<paths.length;++ix) {
      const selected=[paths[ix]],internal=new Set([selected[0].u,selected[0].v]);
      const outside=new Set([selected[0].x,selected[0].y]);
      for(let round=0;round<3;++round) {
        const P=paths[(ix*(11+round)+47*round+19)%paths.length];
        if([P.u,P.v].some(z=>internal.has(z)||outside.has(z))||[P.x,P.y].some(z=>internal.has(z))) continue;
        selected.push(P);internal.add(P.u);internal.add(P.v);outside.add(P.x);outside.add(P.y);
      }
      const cut=new Set(selected.map(P=>P.e)), inserted=new Set();
      for(const P of selected) for(const [x,y] of [[P.x,P.u],[P.u,P.v],[P.v,P.y]]) inserted.add(key(x,y));
      for(let salt=0;salt<4;++salt) {
        const gauge=Array.from({length:N},(_,x)=>pop((x*(salt+1))&((ix+3)%N))%2);
        const row=edges.map(({x,y,i},e)=>inserted.has(key(x,y))||(!internal.has(x)&&!internal.has(y)&&!cut.has(e)&&
          Boolean((pop(x&((1<<i)-1))%2)^gauge[x]^gauge[y])));
        assert(faces.every(f=>!f.es.every(e=>row[e])),'exterior_endpoint_graph_square_free');
        for(const P of selected) {
          const f=faces.find(f=>f.es.includes(P.e)&&f.vs.includes(P.u)&&f.vs.includes(P.v));
          assert(!row[P.e] && f.es.filter(e=>e!==P.e).every(e=>row[e]),'exterior_direct_side_permanently_missing');
        }
      }
    }
  }
}


function sparseVacancyChecks() {
  {const n=3,{edges,faces}=makeCube(n),ref=edges.map(({x,i})=>pop(x&((1<<i)-1))%2);
    const squareMasks=faces.map(f=>f.es.reduce((v,e)=>v|(1<<e),0));
    const coveredMasks=[];for(let g=0;g<256;++g) {
      const G=edges.reduce((m,{x,y},e)=>m|((ref[e]^((g>>x)&1)^((g>>y)&1))<<e),0);
      if(!coveredMasks.includes(G)) coveredMasks.push(G);
    }
    for(const G of coveredMasks) {
      const detours=edges.map((_,e)=>!(G&(1<<e))?squareMasks.filter(
        f=>(f&(1<<e))&&pop(f&G)===3).length:0);
      for(let H=0;H<2**edges.length;++H) if(squareMasks.every(m=>(m&H)!==m)) {
        const removed=pop(G&~H),added=edges.reduce((tot,_,i)=>tot+((H>>i)&1)*detours[i],0);
        assert(added<=(n-1)*removed,'detour_charging_all_comparisons_Q3');
      }
    }
  }
  for(let n=2;n<=6;++n) {
    const {edges,faces}=makeCube(n),N=2**n;
    for(let u=0;u<N;++u) for(let i=0;i<n;++i) for(let k=0;k<n;++k) if(k!==i) {
      const v=u^(1<<i),x=u^(1<<k),y=v^(1<<k);
      assert(new Set([u,v,x,y]).size===4,'active_pair_distinct_label_sites');
      // The reciprocal choice at v is uniquely determined by the proposed mate and return.
      let compatible=0;
      for(let j=0;j<n;++j) for(let l=0;l<n;++l) if(l!==j&&((v^(1<<j))===u)&&((v^(1<<l))===y)) ++compatible;
      assert(compatible===1,'active_pair_unique_reciprocal');
    }
  }
  for(let M=5;M<=80;++M) for(let v=1;v<=Math.floor(M/3);++v)
    for(let a=0;2*a+3*v<=M;++a) {
      const hist=[v,a,M-3*v-2*a,a+2*v],m=BigInt(M),v0=BigInt(v);
      let poly=[1n];
      for(let q=1;q<=6;++q) {
        const next=Array(poly.length+3).fill(0n);
        for(let x=0;x<poly.length;++x) for(let i=0;i<4;++i) next[x+i]+=poly[x]*BigInt(hist[i]);
        poly=next;
        if(q===2&&v===1)assert(poly[0]+poly[1]<m,'two_copy_one_vacancy');
        if(M<=4*q*q*v) continue;
        const z=BigInt(q), lhs=poly.slice(0,q).reduce((s,w)=>s+w,0n)*
          2n**(z-1n)*(m-4n*z*z*v0)**2n;
        assert(lhs<=z*v0*m**(z+1n),'rare_deficit_binomial_bound');
      }
    }
}

function main() {
  sampleProjection();faceSeparation();forestTests();faceWitnesses();
  const ordered=orderedGaugeControls(); momentBoundControls(); relativeDeficitChecks(); saturationControls(); exteriorPathControls(); sparseVacancyChecks();
  return {scope:'finite controls; asymptotic statements have separate proofs',degree:degreeChecks(),checks,ordered};
}
console.log(JSON.stringify(main(),null,2));
