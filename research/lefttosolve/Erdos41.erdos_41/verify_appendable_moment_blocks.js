// Run with Node.js. Counts all pair shifts independently of the quadratic formulas.
// The lift step proves exact digit equalities for one specified site per prime.
// It does not instantiate the simultaneous asymptotic union bound.
"use strict";

const primes = [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];
function assert(test, label) { if (!test) throw new Error(label); }
function run(q) {
  const mod = a => ((a % q) + q) % q;
  const inv = a => {
    for (let b=1;b<q;b++) if (mod(a*b)===1) return b;
    throw new Error("zero denominator");
  };
  const pack = a => (a[0]*q+a[1])*q+a[2];
  const curve = Array.from({length:q},(_,x)=>[x,mod(x*x),mod(x*x*x)]);
  const pairBySum = new Map(), pairs = [];
  const sq = new Uint8Array(q);
  for (let x=0;x<q;x++) {
    sq[mod(x*x)]=1;
    for (let y=0;y<=x;y++) {
      const v=curve[x].map((v,j)=>mod(v+curve[y][j]));
      const elt={x,y,v};
      assert(!pairBySum.has(pack(v)), "pair uniqueness");
      pairs.push(elt); pairBySum.set(pack(v),elt);
    }
  }
  const hist = new Uint32Array(q*q*q);
  for(const P of pairs) for(const Q of pairs) {
    hist[(mod(P.v[0]-Q.v[0])*q+mod(P.v[1]-Q.v[1]))*q+mod(P.v[2]-Q.v[2])]++;
  }
  const char = a => mod(a)===0?0:(sq[mod(a)]?1:-1);
  const inv3=inv(3);
  let unit=0, generic=0, vertical=0, old=0;
  for(let A=0;A<q;A++) for(let B=0;B<q;B++) for(let C=0;C<q;C++) {
    if(A===0 && B===0 && C===0) continue;
    const actual=hist[pack([mod(2*A),mod(2*B),mod(2*C)])];
    if(A===0 && B===0) { assert(actual===0,"vertical"); vertical++; continue; }
    if(A===0) {
      assert(4*actual===q+1+char(B)+char(-B),"linear chart"); unit++;
    } else {
      const m=mod(B*inv(mod(2*A)));
      const d=mod(C*inv(mod(3*A))-A*A*inv3-m*m);
      let counted=0;
      for(let t=0;t<q;t++) counted+=sq[mod(t*t+d)]*sq[mod((t+A)*(t+A)+d)];
      assert(counted===actual,"quadratic chart");
      if(d===0) { assert(actual===q,"old-single gap"); old++; continue; }
      generic++;
    }
    assert(4*actual>=q-2*Math.sqrt(q)-3 && 4*actual<=q+2*Math.sqrt(q)+5,"Hasse window");
  }
  let total=0;
  for (const v of hist) total+=v;
  assert(total===pairs.length*pairs.length,"total rows");
  const target=[0,0,1], matching=[], used=new Set();
  for(let u=0;u<q;u++) {
    if(used.has(u)) continue;
    const h=target.map((v,j)=>mod(v-curve[u][j]));
    for(const Q of pairs) {
      const P=pairBySum.get(pack(Q.v.map((v,j)=>mod(v+h[j]))));
      if(!P) continue;
      const ids=[u,P.x,P.y,Q.x,Q.y];
      if(new Set(ids).size<5 || ids.some(x=>used.has(x))) continue;
      matching.push(ids); for(const x of ids) used.add(x); break;
    }
  }
  assert(matching.length>=Math.floor(((q-3-2*Math.sqrt(q))/4-6)/10),"matching bound");
  const corrections=new Map();
  for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++)
  for(let d=0;d<6;d++)for(let e=0;e<6;e++) corrections.set(a+b+c-d-e,[a,b,c,d,e]);
  assert(corrections.size===26,"sheet range");
  const M=19*q, td=target.map((v,j)=>v+[-8,10,-3][j]*q);
  const val=d=>(d[0]*M+d[1])*M+d[2];
  const sheets=curve.map((v,x)=>v.map((_,j)=>(5*x+2*j)%6));
  for(const ids of matching) for(let j=0;j<3;j++) {
    const cmp=ids.reduce((t,x,i)=>t+(i<3?1:-1)*curve[x][j],0);
    const assignments=corrections.get((td[j]-cmp)/q);
    assert(assignments,"admissible sheet correction");
    ids.forEach((x,i)=>sheets[x][j]=assignments[i]);
  }
  const B=curve.map((v,x)=>val(v.map((d,j)=>d+q*sheets[x][j])));
  for(const ids of matching) assert(ids.reduce((a,x,i)=>a+(i<3?1:-1)*B[x],0)===val(td),"true integer witness");
  const sorted=[...B].sort((a,b)=>a-b), summed=pairs.map(P=>B[P.x]+B[P.y]).sort((a,b)=>a-b);
  for(let i=1;i<q;i++) assert(sorted[i]-sorted[i-1]>q*q,"singleton separation");
  for(let i=1;i<summed.length;i++) assert(summed[i]-summed[i-1]>q,"pair separation");
  const triples=new Set();
  for(let x=0;x<q;x++) for(let y=0;y<=x;y++) for(let z=0;z<=y;z++) {
    const v=B[x]+B[y]+B[z];assert(!triples.has(v),"B3 integer"); triples.add(v);
  }
  if(q<=7) for(let x=0;x<q;x++) for(let a=0;a<6;a++) for(let b=0;b<6;b++) for(let c=0;c<6;c++) {
    const y=val(curve[x].map((v,j)=>v+q*[a,b,c][j]));
    if(y===B[x]) continue;
    const extras=[3*y,...B.map(v=>v+2*y),...pairs.map(P=>B[P.x]+B[P.y]+y)];
    assert(new Set(extras).size===extras.length && extras.every(v=>!triples.has(v)),"individual addability");
  }
  return {q,shifts:hist.length-1,vertical,old,linear:unit,quartic:generic,
    modularRows:total,disjointIntegerWitnesses:matching.length};
}
let totalChecked=0;
for (const q of primes) {
  const out=run(q);console.log(JSON.stringify(out));totalChecked+=out.shifts;
}
console.log("Nonzero shifts checked: "+totalChecked);
