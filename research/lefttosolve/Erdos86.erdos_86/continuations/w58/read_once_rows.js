"use strict";

// Run with node read_once_rows.js. All enumeration and seed choices are fixed.
function auditTrees() {
  const memo = new Map();
  function trees(start, n) {
    const key = start + "/" + n;
    if (!memo.has(key)) {
      const out = [];
      if (n === 1) out.push({bit:1<<start, leaves:1});
      for (let a=1; a<n; a++) for (const left of trees(start,a)) {
        for (const right of trees(start+a,n-a)) {
          out.push({left, right, bit:left.bit|right.bit, leaves:n});
        }
      }
      memo.set(key,out);
    }
    return memo.get(key);
  }
  function count(mask) {
    let n=0;
    while (mask) { mask &= mask-1; n++; }
    return n;
  }
  function outgroup(t, triple) {
    const left = t.left.bit & triple, right = t.right.bit & triple;
    if (!left) return outgroup(t.right,triple);
    if (!right) return outgroup(t.left,triple);
    return count(left)===1 ? left : right;
  }
  function permutations(n) {
    const result=[];
    function walk(p,mask) {
      if (p.length===n) result.push(p);
      for (let i=0;i<n;i++) if (!(mask & (1<<i))) walk([...p,i],mask | (1<<i));
    }
    walk([],0); return result;
  }
  function monochrome(order, outgroups) {
    let common=-1;
    for (let a=0;a<order.length;a++) for (let b=a+1;b<order.length;b++) {
      for (let c=b+1;c<order.length;c++) {
        const x=1<<order[a], y=1<<order[b], z=1<<order[c];
        const bit=outgroups[x|y|z];
        const position = bit===x ? 0 : bit===y ? 1 : 2;
        if (common<0) common=position;
        if (position!==common) return false;
      }
    }
    return true;
  }
  function inspect(t, colors) {
    const q=colors.length;
    // A color induces a comb iff no split has at least two of it on both sides.
    function comb(v,mask) {
      if (!v.left) return true;
      return (count(v.left.bit & mask)<2 || count(v.right.bit & mask)<2)
        && comb(v.left,mask) && comb(v.right,mask);
    }
    const combs=colors.every(mask=>comb(t,mask));
    if (combs) {
      const allNodes=[];
      function collect(v) {allNodes.push(v);if(v.left){collect(v.left);collect(v.right);}}
      collect(t);
      for (const mask of colors) {
        const chain=allNodes.filter(v=>count(v.bit & mask)>=2);
        for (const u of chain) for (const v of chain) {
          if ((u.bit & v.bit)!==u.bit && (u.bit & v.bit)!==v.bit) throw Error("color-rich chain");
        }
      }
    }
    const rich=v=>colors.some(mask=>count(v.bit & mask)>=2);
    let tips=0, forks=0, segments=0, maxPendant=0;
    function visit(v,start) {
      if (!rich(v)) {maxPendant=Math.max(maxPendant,v.leaves);return;}
      if (start) segments++;
      const l=rich(v.left),r=rich(v.right);
      if (!l && !r) tips++;
      if (l && r) forks++;
      visit(v.left,l && r); visit(v.right,l && r);
    }
    visit(t,true);
    if (combs && (tips>q || forks>Math.max(0,q-1) || segments>2*q-1 || maxPendant>q))
      throw Error("rich skeleton");
    return {combs,tips,forks,segments,maxPendant};
  }
  const totals={plane_trees:0,row_orders_and_positions:0,tagged_two_color_passes:0,
    three_color_comb_partitions:0,max_two_color_forks:0,max_three_color_forks:0};
  for (let n=2;n<=6;n++) {
    const orders=permutations(n);
    for (const tree of trees(0,n)) {
      totals.plane_trees++;
      const outgroups=Array(1<<n);
      for(let s=0;s<(1<<n);s++) if(count(s)===3)outgroups[s]=outgroup(tree,s);
      const two=new Map();
      for (const order of orders) {
        let mask=0;
        for (let gap=0;gap<=n;gap++) {
          totals.row_orders_and_positions++;
          const pre=order.slice(0,gap),post=order.slice(gap);
          if (monochrome(pre,outgroups) && monochrome(post,outgroups)) {
            if(!two.has(mask))two.set(mask,inspect(tree,[mask,tree.bit^mask]));
            const r=two.get(mask);
            if(!r.combs)throw Error("tag homogeneity did not give a comb");
            totals.tagged_two_color_passes++;
            totals.max_two_color_forks=Math.max(totals.max_two_color_forks,r.forks);
          }
          if(gap<n)mask|=1<<order[gap];
        }
      }
      for (let code=0;code<3**n;code++) {
        const colors=[0,0,0]; let a=code;
        for (let i=0;i<n;i++) {colors[a%3]|=1<<i; a=Math.floor(a/3);}
        const r=inspect(tree,colors);
        if(r.combs) {
          totals.three_color_comb_partitions++;
          totals.max_three_color_forks=Math.max(totals.max_three_color_forks,r.forks);
        }
      }
    }
  }
  return totals;
}

function auditSpines() {
  function assert(ok,message) { if(!ok)throw Error(message); }
  function pop(x) { let k=0; while(x){x&=x-1;k++;} return k; }
  const cached=new Map();
  function step(bits,table) {
    const key=bits.join(",")+"/"+table;
    if (cached.has(key))return cached.get(key);
    const arity=bits.length, count=1<<arity, distinct=[...new Set(bits)];
    let reset=false;
    for(let v=0;v<(1<<distinct.length);v++) {
      let b=0;
      for(let j=0;j<arity;j++)b|=((v>>distinct.indexOf(bits[j]))&1)<<j;
      if(((table>>b)&1)===((table>>(b+count))&1))reset=true;
    }
    const obj={bits,table,count,reset,distinct}; cached.set(key,obj); return obj;
  }
  function input(x,bits) {
    let b=0; for(let j=0;j<bits.length;j++)b|=((x>>bits[j])&1)<<j;
    return b;
  }
  function cut(seq,L) {
    const hits=seq.map((st,i)=>st.reset?i:-1).filter(i=>i>=0);
    const truncated=hits.length>L, tail=truncated?hits.slice(-L):[];
    const suffix=seq.slice(truncated?tail[0]:0);
    // A deterministic packing gives an independent subcollection even for shared bits.
    const occupied=new Set(); let pack=0;
    for(const i of tail)if(seq[i].distinct.every(b=>!occupied.has(b))) {
      pack++; for(const b of seq[i].distinct)occupied.add(b);
    }
    return {truncated,suffix,pack};
  }
  function original(seq,x,init) {
    let s=init;
    for(const t of seq)s=(t.table>>(input(x,t.bits)+s*t.count))&1;
    return s;
  }
  function candidate(c,x,init) {
    let s=c.truncated?0:init, cert=!c.truncated;
    for(const t of c.suffix) {
      const b=input(x,t.bits),lo=(t.table>>b)&1,hi=(t.table>>(b+t.count))&1;
      cert=cert || lo===hi; s=s?hi:lo;
    }
    return [s,cert];
  }
  function degree(values,n) {
    const a=values.slice();
    for(let j=0;j<n;j++)for(let x=0;x<a.length;x++)if(x & (1<<j))a[x]^=a[x^(1<<j)];
    let d=0; for(let x=1;x<a.length;x++)if(a[x])d=Math.max(d,pop(x)); return d;
  }
  const totals={distinct_one_bit_step_triples:16**3,distinct_two_bit_step_pairs:256**2,
    one_bit_three_step_cases:0,two_bit_two_step_cases:0,
    representative_one_spines:0,representative_three_spines:0,
    shared_bit_three_spines:0,tight_spine_cases:0,truncated_branch_tests:0,
    vertex_assignments:0,missed_vertex_assignments:0,max_observed_degree:0};
  function run(config,L,record,shared=false) {
    const {n,seq,bases,gate}=config, size=1<<n, cuts=seq.map(z=>cut(z,L));
    const out=new Uint8Array(size);
    let miss=0, failure=0;
    for(let x=0;x<size;x++) {
      const v=bases.map(base=>base(x)), cert=[];
      let actual,held;
      if(seq.length===1) {
        actual=original(seq[0],x,v[0]);
        const [s,ok]=candidate(cuts[0],x,v[0]); held=s; cert.push(ok);
      }else{
        const left=original(seq[0],x,v[0]),right=original(seq[1],x,v[1]);
        actual=original(seq[2],x,(gate>>(left+2*right))&1);
        const [a,ca]=candidate(cuts[0],x,v[0]),[b,cb]=candidate(cuts[1],x,v[1]);
        const [h,ch]=candidate(cuts[2],x,(gate>>(a+2*b))&1);
        held=h; cert.push(ca,cb,ch);
      }
      const ok=cert.every(Boolean);
      if(ok)assert(held===actual,"certified state is wrong");
      out[x]=ok?held:0;
      assert(out[x]<=actual,"one-sided approximation");
      failure+=!ok; miss+=actual-out[x];
    }
    const active=cuts.filter(c=>c.truncated);
    if(shared) {
      const power=Math.max(0,...active.map(c=>c.pack));
      const numerator=active.reduce((a,c)=>a+3**c.pack*4**(power-c.pack),0);
      assert(failure*4**power<=size*numerator,"independent reset packing bound");
    }else{
      assert(active.every(c=>c.pack===L),"read-once reset packing");
      assert(failure*4**L<=active.length*size*3**L,"independent reset union bound");
    }
    assert(miss<=failure,"missed mass");
    const d=degree(out,n), upper=seq.length===1 ? 4*L+4 : 12*L+8;
    assert(d<=upper,"GF(2) degree");
    totals[record]++; totals.vertex_assignments+=size; totals.missed_vertex_assignments+=miss;
    totals.truncated_branch_tests+=active.length;
    totals.max_observed_degree=Math.max(totals.max_observed_degree,d);
    return {size,miss,degree:d};
  }
  const zero=()=>0,one=()=>1;
  // Enumerate every transition truth table, including arbitrary negating bijections.
  for(let a=0;a<16;a++)for(let b=0;b<16;b++)for(let c=0;c<16;c++) {
    const seq=[[step([0],a),step([1],b),step([2],c)]];
    for(const base of [zero,one])for(const L of [1,2])
      run({n:3,seq,bases:[base]},L,"one_bit_three_step_cases");
  }
  for(let a=0;a<256;a++)for(let b=0;b<256;b++) {
    const seq=[[step([0,1],a),step([2,3],b)]];
    run({n:4,seq,bases:[one]},1,"two_bit_two_step_cases");
  }
  let seed=0x5a17e86;
  function next() {seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
  const baseA=x=>Number(!(x&1) || !(x&2)),baseB=x=>Number(!!(x&4)!==!!(x&8));
  const widths=[[2,1,1,2,1,1,1,1],[1,1,1,1,1,1,1,1,1,1]];
  for(let j=0;j<24;j++) {
    let at=2; const seq=widths[j%2].map(w=>{
      const bits=Array.from({length:w},()=>at++);return step(bits,next()%(1<<(2*(1<<w))));
    });
    run({n:at,seq:[seq],bases:[baseA]},1+j%3,"representative_one_spines");
  }
  for(let j=0;j<16;j++){
    let at=4;
    const seq=[[1,1,1],[1,1,1],[2,1,1]].map(width=>width.map(w=>{
      const bits=Array.from({length:w},()=>at++); return step(bits,next()%(1<<(2*(1<<w))));
    }));
    run({n:at,seq,bases:[baseA,baseB],gate:next()%16},1+j%2,"representative_three_spines");
  }
  for(let j=0;j<16;j++) {
    // Each base variable occurs once, and every transition bit occurs at most twice.
    // The two occurrences of bit 9 in one chunk are evaluated at the same value.
    const set=[[[4,5],[4,6],[7]],[[5],[8],[9,9]],[[6,7],[8,10],[10,11]]];
    const seq=set.map(row=>row.map(bits=>step(bits,next()%(1<<(2*(1<<bits.length))))));
    run({n:12,seq,bases:[baseA,baseB],gate:next()%16},1+j%2,"shared_bit_three_spines",true);
  }
  const tight=[];
  for (const branches of [1,3]) for(let L=1;L<=(branches===1?5:3);L++) {
    let pos=0;
    const seq=Array.from({length:branches},()=>[step([],3),
      ...Array.from({length:L},()=>step([pos++,pos++],0xf1))]);
    const r=run({n:pos,seq,bases:branches===1?[one]:[one,one],gate:8},L,"tight_spine_cases");
    const accepted=(4**L-3**L)**branches;
    assert(r.size-r.miss===accepted && r.degree===2*L*branches,"tight reset example");
    tight.push({branches,L,assignments:r.size,missed:r.miss,degree:r.degree});
  }
  const seq=Array.from({length:6},(_,i)=>step([2*i,2*i+1],0x78));
  const perm=run({n:12,seq:[seq],bases:[one]},1,"tight_spine_cases");
  assert(perm.miss===0 && perm.degree===2,"six arbitrary permutation chunks");
  totals.tight_examples=tight;
  return totals;
}

console.log(JSON.stringify({trees:auditTrees(),spines:auditSpines()},null,2));
