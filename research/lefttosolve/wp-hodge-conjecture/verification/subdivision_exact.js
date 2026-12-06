"use strict";

// Run with Node: node subdivision_exact.js
// Coefficients of chains are integers. Every coordinate, determinant and bound
// is represented by integral numerators and a strictly positive denominator.
function run() {
  function check(ok, label) { if (!ok) throw new Error(label); }
  const abs = x => x < 0n ? -x : x;
  function gcd(a,b) { a=abs(a); b=abs(b); while (b) [a,b]=[b,a%b]; return a; }
  function lcm(a,b) { return a/gcd(a,b)*b; }
  const facts = [1n];
  for (let i=1;i<=9;i++) facts.push(facts[i-1]*BigInt(i));
  const ids = new Map(), coords=[];
  function intern(ns, denominator) {
    const g = ns.reduce(gcd,denominator);
    const nums=ns.map(x=>x/g), d=denominator/g;
    const key=nums.join(",")+"/"+d;
    if (!ids.has(key)) { ids.set(key,coords.length); coords.push({nums,d}); }
    return ids.get(key);
  }
  function vertex(dim,i) {return intern(Array.from({length:dim},(_,j)=>i===j?1n:0n),1n);}
  function weighted(word,weights) {
    const D=word.reduce((d,id)=>lcm(d,coords[id].d),1n);
    let ns=Array(coords[word[0]].nums.length).fill(0n);
    for (let j=0;j<word.length;j++) {
      const v=coords[word[j]], c=weights[j]*(D/v.d);
      ns=ns.map((a,i)=>a+c*v.nums[i]);
    }
    return intern(ns,D*weights.reduce((a,b)=>a+b,0n));
  }
  function center(word) { return weighted(word,word.map(()=>1n)); }
  function add(m,k,c) {const s=(m.get(k)||0n)+c;if(s)m.set(k,s);else m.delete(k);}
  const split=k=>k.split(",").map(Number), key=w=>w.join(",");
  function same(a,b) { return a.size===b.size && [...a].every(([k,v])=>b.get(k)===v); }
  function signed(i) {return i%2?-1n:1n;}
  function face(w,i) {return w.filter((_,j)=>j!==i);}
  const memo=new Map();
  function sd(w) {
    const k=key(w);
    if(memo.has(k))return memo.get(k);
    const m=new Map();
    if(w.length===1)m.set(k,1n);
    else {
      const a=center(w);
      w.forEach((_,i)=>{for(const [tail,q] of sd(face(w,i)))add(m,a+","+tail,signed(i)*q);});
    }
    memo.set(k,m);
    return m;
  }
  function bd(m) {
    const out=new Map();
    for(const [k,q] of m) {
      const w=split(k);
      if(w.length>1)w.forEach((_,i)=>add(out,key(face(w,i)),signed(i)*q));
    }
    return out;
  }
  function linear(m,op) {const out=new Map();for(const [k,q] of m)for(const [v,a] of op(split(k)))add(out,v,q*a);return out;}
  function unit(w) {return new Map([[key(w),1n]]);}
  function *orders(items,a=[]) {
    if(!items.length){yield a;return;}
    for(let i=0;i<items.length;i++)yield*orders(face(items,i),[...a,items[i]]);
  }
  function flags(w) {
    const out=new Map();
    for(const p of orders(w.map((_,i)=>i))) {
      let inv=0;
      for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++)if(p[i]>p[j])inv++;
      add(out,key(p.map((_,i)=>center(p.slice(i).map(x=>w[x])))),signed(inv));
    }
    return out;
  }
  function det(A) {
    const n=A.length;
    if(!n)return 1n;
    A=A.map(r=>r.slice());
    let prev=1n,answerSign=1n;
    for(let i=0;i<n-1;i++) {
      let k=i;while(k<n&&!A[k][i])k++;if(k===n)return 0n;
      if(k!==i){[A[i],A[k]]=[A[k],A[i]];answerSign=-answerSign;}
      for(let j=i+1;j<n;j++)for(let r=i+1;r<n;r++){
        const t=A[j][r]*A[i][i]-A[j][i]*A[i][r];
        check(t%prev===0n,"nonexact Bareiss division");A[j][r]=t/prev;
      }
      prev=A[i][i];
    }
    return answerSign*A[n-1][n-1];
  }
  const counts={standard:[],degenerateWords:0,degenerateFlags:0,affineNaturality:0,
    iteratedChains:0,roundingWeights:0,chainCombinations:0,negativeControls:0};
  function core(w) {
    const rec=sd(w),independent=flags(w);
    check(same(rec,independent),"recursive subdivision differs from permutation flags");
    check(same(bd(rec),linear(bd(unit(w)),sd)),"boundary-subdivision");
    check(!bd(bd(unit(w))).size,"boundary squared");
  }
  for(let d=0;d<=6;d++) {
    const w=Array.from({length:d+1},(_,i)=>vertex(d+1,i));
    core(w);
    const m=sd(w);check(BigInt(m.size)===facts[d+1],"flag cardinality");
    let signedVolume=0n;
    for(const [k,c] of m) {
      const pts=split(k).map(i=>coords[i]);
      const D=pts.reduce((acc,v)=>lcm(acc,v.d),1n);
      const A=pts.slice(1).map(p=>p.nums.slice(1).map((x,i)=>D/p.d*x-D/pts[0].d*pts[0].nums[i+1]));
      const numerator=det(A);check(numerator*facts[d+1]===c*D**BigInt(d),"orientation/volume");
      for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++)for(let a=0;a<w.length;a++) {
        const x=pts[i],y=pts[j];check(abs(x.nums[a]*y.d-y.nums[a]*x.d)*BigInt(d+1)<=BigInt(d)*x.d*y.d,"mesh contraction");
      }
      signedVolume+=c*c;
    }
    check(signedVolume===facts[d+1],"positive tiled volume");
    counts.standard.push({degree:d,orientedTopSimplices:m.size});
  }
  function allWords(vertices,length,cb,prefix=[]) {
    if(prefix.length===length){cb(prefix);return;}
    for(const v of vertices)allWords(vertices,length,cb,[...prefix,v]);
  }
  const abc=[0,1,2].map(j=>vertex(3,j));
  for(let k=1;k<=5;k++)allWords(abc,k,w=>{
    core(w);counts.degenerateWords++;counts.degenerateFlags+=Number(facts[k]);
  });
  const plane=[intern([1n,-2n],3n),intern([4n,5n],7n),intern([-4n,3n],2n)];
  function affine(u) {
    const v=coords[u];return intern([2n*v.nums[0]+3n*v.nums[1]-v.d,v.nums[0]-v.nums[1]+2n*v.d],v.d);
  }
  function project(u) {const v=coords[u];return intern([v.nums[0]+v.nums[1]],v.d);}
  function mapped(m,f) {const out=new Map();for(const [k,q] of m)add(out,key(split(k).map(f)),q);return out;}
  for(let k=1;k<=5;k++)allWords(plane,k,w=>{
    for(const f of [affine,project,()=>vertex(1,0)]){
      check(same(mapped(sd(w),f),sd(w.map(f))),"affine naturality");counts.affineNaturality++;
    }
  });
  for(let d=1;d<=3;d++){
    const base=Array.from({length:d+1},(_,i)=>vertex(d+1,i));
    const m=unit(base),rev=unit(base.slice().reverse());
    for(const [k,c]of rev)add(m,k,-3n*c);
    let z=m;for(let step=1;step<=2;step++){
      const t=linear(z,sd); check(same(bd(t),linear(bd(z),sd)),"iterated chain");
      counts.iteratedChains++;z=t;
    }
    counts.chainCombinations++;
  }
  function *compositions(n,k,p=[]) {if(k===1){yield [...p,n];return;}for(let i=0;i<=n;i++)yield*compositions(n-i,k-1,[...p,i]);}
  for(const a of compositions(7,3))for(const b of compositions(5,3)){
    // Linear interpolation between the original vertex points and three rounded
    // rational points; the convex coefficients (including zero) stay unchanged.
    const input=plane, rounded=plane.map((u,k)=>{const v=coords[u];return intern(v.nums.map((x,j)=>3n*x+BigInt(b[(k+j)%3]-2)*v.d),3n*v.d);});
    const w=a.map(BigInt),x=coords[weighted(input,w)],y=coords[weighted(rounded,w)];
    const err=Math.max(...b.map(i=>Math.abs(i-2)));
    for(let i=0;i<x.nums.length;i++)check(3n*abs(x.nums[i]*y.d-y.nums[i]*x.d)<=BigInt(err)*x.d*y.d,"rounded barycentric distortion");
    counts.roundingWeights++;
  }
  const triangle=sd(abc),bad=new Map(triangle);const first=bad.keys().next().value;bad.set(first,-bad.get(first));
  check(!same(bd(bad),linear(bd(unit(abc)),sd)),"orientation corruption survived");counts.negativeControls++;
  check(center([abc[0],abc[0],abc[1]])!==center([abc[0],abc[1]]),"lost vertex multiplicity");counts.negativeControls++;
  return {schema:1,arithmetic:"integer chain coefficients, BigInt numerator/denominator coordinates, exact Bareiss determinants",counts};
}
if (typeof module !== "undefined" && require.main === module) console.log(JSON.stringify(run(),null,2));
