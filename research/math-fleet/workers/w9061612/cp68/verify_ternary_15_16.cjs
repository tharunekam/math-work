#!/usr/bin/env node
// Run from the repository root with Node.js. No packages are required.
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const crypto = require('node:crypto');
const input = 'research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899/resume_20261206/w05-hosted-47666021395-1/pending-input40.json';
const bytes = fs.readFileSync(input);
assert.equal(crypto.createHash('sha256').update(bytes).digest('hex'),
             'ea8248df64de72fdb5dd7601fcc32f0f1df6a45381d1e201f8ced6f1d7bad8b7');
const cases = JSON.parse(bytes).filter(r => r.arity === 3);
assert.equal(cases.length,30);
const number = Number(process.argv[2]);
assert([15,16].includes(number));
const row = cases[number-1];
const key = (a,b) => b-a<=6 ? [a,b-a] : [b,13+a-b];
function intervals([a,b]) {
  const k=2*(6*a+b-1);
  return [...row.ranks.slice(k,k+2)].map(Number);
}

// Express each squared within-tree distance as an integer cosine sum. Walk
// the unique path between each pair and turn at intermediate fan sites.
function geometry() {
  const graph = Array.from({length:13},()=>[]);
  function edge(a,b) {graph[a].push(b); graph[b].push(a);}
  for (let i=0;i<13;i++) {
    if (!row.J.includes((i+7)%13)) edge(i,(i+6)%13);
    if (row.J.includes(i) && !(row.mask>>i&1)) edge(i,(i+5)%13);
  }
  graph.forEach((adj,i)=>adj.sort((a,b)=>(a+13-i)%13-(b+13-i)%13));
  const groups=new Map();
  for (let a=0;a<13;a++) {
    const paths=new Map([[a,[a]]]), queue=[a];
    for (const i of queue) for (const j of graph[i]) if (!paths.has(j)) {
      paths.set(j,[...paths.get(i),j]); queue.push(j);
    }
    for (let b=a+1;b<13;b++) if (paths.has(b)) {
      const p=paths.get(b), turns=[[0,0,0]];
      for (let j=1;j<p.length-1;j++) {
        const adj=graph[p[j]], from=adj.indexOf(p[j-1]), to=adj.indexOf(p[j+1]);
        const e=[...turns.at(-1)];
        for (let k=Math.min(from,to);k<Math.max(from,to);k++) {
          const label=Number(row.word[adj[k]]);
          assert(label>=1 && label<=3);
          e[label-1]+=Math.sign(to-from);
        }
        turns.push(e);
      }
      const form=new Map();
      for (const [j,f] of turns.entries()) for (const [k,g] of turns.entries()) {
        let d=f.map((v,i)=>v-g[i]);
        if ((d.find(v=>v!==0)||0)<0) d=d.map(v=>-v);
        const ex=d.join(',');
        form.set(ex,(form.get(ex)||0)+((j+k)%2===0?1:-1));
      }
      const desc=[...form].filter(([k,v])=>v).sort(([f],[g])=>f.localeCompare(g))
                          .map(([e,v])=>e.replaceAll(',','')+'='+v).join('/');
      if (!groups.has(desc)) groups.set(desc,[]);
      groups.get(desc).push(key(a,b));
    }
  }
  assert.equal([...groups.values()].flat().length,26);
  return groups;
}
const groups=geometry(), descriptors=[...groups.keys()];
const intervalsByGroup=[...groups.values()].map(edges=>{
  const v=edges.map(intervals);
  return [Math.max(...v.map(x=>x[0])),Math.min(...v.map(x=>x[1]))];
});

// Integer polynomial arithmetic. Coefficients are in ascending order.
const zero=[0n],one=[1n],X=[0n,1n],constant=n=>[BigInt(n)];
function trim(a){while(a.length>1 && a.at(-1)===0n)a.pop();return a;}
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const scale=(k,a)=>trim(a.map(v=>BigInt(k)*v));
const sub=(a,b)=>add(a,scale(-1,b));
function mul(a,b){
  const v=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]+=a[i]*b[j];
  return trim(v);
}
const power=(a,k)=>Array.from({length:k}).reduce(v=>mul(v,a),one);
const intGCD=(a,b)=>b?intGCD(b,a%b):(a<0n?-a:a);
function primitive(p){
  let g=p.reduce(intGCD,0n); if(!g)return zero;
  if(p.at(-1)<0n)g=-g;
  return p.map(v=>v/g);
}
const isZero=p=>p.length===1&&p[0]===0n;
function gcd(a,b){
  a=primitive(a);b=primitive(b);
  while(!isZero(b)){
    let r=a;
    while(!isZero(r)&&r.length>=b.length){
      const shift=Array(r.length-b.length).fill(0n);
      r=primitive(sub(scale(b.at(-1),r),[...shift,...scale(r.at(-1),b)]));
    }
    [a,b]=[b,r];
  }
  return a;
}
function gram([a,b,c,d,e,f]){
  const u=sub(add(a,b),d),v=sub(add(a,c),e),w=sub(add(b,c),f);
  let result=add(scale(8,mul(mul(a,b),c)),scale(2,mul(mul(u,v),w)));
  for(const [s,q] of [[a,w],[b,v],[c,u]])result=sub(result,scale(2,mul(s,power(q,2))));
  return result;
}
function verify15(){
  assert.deepEqual([row.J,row.mask,row.word],[[0,1,2,4],19,'0220300110220']);
  assert.deepEqual(descriptors,DESCRIPTORS[15]);
  assert.deepEqual(intervalsByGroup,[[8,8],[2,2],[3,3],[7,7],[6,6],[3,3],[6,6],[1,1],[2,3],[3,3]]);
  // F(s,t)=3-2cos(s)-2cos(t)+2cos(s+t). Rank 6 ties F(beta,2alpha)
  // and F(beta,gamma). Both second arguments are in (0,pi/3) because their
  // chord squares are below the diameter. F's derivative in t is
  // -4 sin(beta/2) cos(t+beta/2)<0, hence gamma=2alpha in BOTH raw cases.
  // The group at index 8 therefore has rank 3. Rank 3 also sets
  // (2-2cos(beta))(2+2cos(beta+2alpha))=2-2cos(2alpha).
  // Taking positive square roots gives sin(alpha+beta)=2sin(alpha).
  const ranks=[8,2,3,7,6,3,6,1,3,3], fixed=new Map();
  [...groups.values()].forEach((edges,i)=>edges.forEach(e=>fixed.set(e.join(','),ranks[i])));
  const quartet=[0,2,7,8], opt=[];
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const e=key(quartet[i],quartet[j]), k=fixed.get(e.join(','));
    const [lo,hi]=k===undefined?intervals(e):[k,k];
    assert.equal(lo,hi);opt.push(lo);
  }
  assert.deepEqual(opt,[3,7,6,8,8,1]);
  // c=cos(alpha), h=cos(alpha+beta)>0, with h^2=4c^2-3.
  // v=2c+h has sqrt(3)<v<3 and (c,h)=((v^2+3)/(4v),(v^2-3)/(2v)).
  const D=scale(16,power(X,2)), C=add(power(X,2),constant(3)), H=sub(power(X,2),constant(3));
  const cc=power(C,2), b=add(scale(2,mul(C,H)),scale(2,sub(D,cc))); // D cos(beta)
  const lengths={1:sub(scale(2,D),scale(8,mul(X,C))),3:scale(4,sub(D,cc)),
     6:sub(scale(4,cc),scale(3,D)),7:add(sub(sub(scale(3,D),scale(8,mul(X,C))),scale(2,b)),scale(16,mul(X,H))),8:D};
  const actual=primitive(gram(opt.map(k=>lengths[k])));
  const factors=[X,power(add(X,constant(3)),2),power(sub(X,one),2),
                 power(sub(X,constant(3)),2),power(sub(power(X,2),constant(3)),2)];
  assert.deepEqual(actual,factors.reduce(mul,one));
  return {raw_assignments:2,remaining_after_monotonicity:1,ranks,quartet,edge_ranks:opt,
    parameter:'v=2cos(alpha)+cos(alpha+beta), sqrt(3)<v<3',
    primitive_gram:actual.map(String),factorization:'v(v+3)^2(v-1)^2(v-3)^2(v^2-3)^2'};
}
function verify16(){
  assert.deepEqual([row.J,row.mask,row.word],[[0,1,2,5],38,'0022030022011']);
  assert.deepEqual(descriptors,DESCRIPTORS[16]);
  assert.deepEqual(intervalsByGroup,[[8,8],[2,3],[1,1],[2,2],[3,3],[7,7],[6,6],[3,3],[6,6],[7,7]]);
  const square=p=>power(p,2), less=p=>sub(one,p);
  const G=c=>add(add(sub(scale(16,power(c,4)),scale(16,power(c,3))),sub(scale(4,c),scale(4,square(c)))),one);
  const cosGamma=c=>sub(one,scale(4,mul(square(c),less(c))));
  const U=c=>square(sub(scale(2,c),one));
  // In the rank-2 case beta=2alpha. Write a=cos(alpha), c=cos(beta),
  // g=cos(gamma). Rank 7 determines H=2sin(alpha)sin(gamma);
  // rank 6 uses sin(2alpha)=2a sin(alpha). The sine norm gives psi.
  const a=X,c=sub(scale(2,square(a)),one),g=cosGamma(c);
  const F=s=>add(sub(sub(constant(3),scale(2,s)),scale(2,g)),scale(2,mul(s,g)));
  const H=sub(F(a),U(c)), phi=sub(sub(F(c),scale(2,mul(a,H))),G(c));
  const psi=sub(square(H),scale(4,mul(less(square(a)),less(square(g)))));
  const first=gcd(phi,psi);
  assert.deepEqual(first,mul(sub(square(a),one),sub(scale(2,square(a)),one)));
  // In the rank-3 case gamma=2alpha. Set b=cos(beta) and A=cos(alpha)^2.
  // Rank 6 is G(b)=(2cos(gamma)-1)^2. Rank 7 is
  // U(b)=8cos(alpha)^3-4cos(alpha)^2-8cos(alpha)+5.
  const b=X,j=cosGamma(b),A=sub(one,scale(2,mul(square(b),less(b))));
  const u=sub(G(b),square(sub(scale(2,j),one)));
  const v=sub(mul(square(scale(8,sub(A,one))),A),square(add(sub(U(b),constant(5)),scale(4,A))));
  const second=gcd(u,v);
  assert.deepEqual(second,mul(b,sub(b,one)));
  return {raw_assignments:2,cases:[
    {group1_rank:2,variable:'a=cos(alpha), 1/2<2a^2-1<1',equalities:[phi,psi].map(p=>p.map(String)),gcd:first.map(String),factorization:'(a-1)(a+1)(2a^2-1)'},
    {group1_rank:3,variable:'b=cos(beta), 1/2<b<1',equalities:[u,v].map(p=>p.map(String)),gcd:second.map(String),factorization:'b(b-1)'}]};
}
const DESCRIPTORS={
  "15": [
    "000=1",
    "000=2/010=-2",
    "000=4/010=-4/200=-2/210=4/220=-2",
    "000=3/010=-2/100=-2/110=2",
    "000=3/010=-2/200=-2/210=2",
    "000=2/001=-2",
    "000=3/001=-2/010=-2/011=2",
    "000=2/100=-2",
    "000=2/200=-2",
    "000=4/001=-2/010=-4/011=4/021=-2"
  ],
  "16": [
    "000=1",
    "000=2/200=-2",
    "000=2/100=-2",
    "000=2/010=-2",
    "000=4/010=-6/020=4/030=-2",
    "000=3/010=-4/020=2",
    "000=5/010=-8/020=6/030=-4/040=2",
    "000=2/001=-2",
    "000=3/001=-2/200=-2/201=2",
    "000=3/001=-2/100=-2/101=2"
  ]
};
const result=number===15?verify15():verify16();
console.log(JSON.stringify({ternary_index:number,word:row.word,marked:row.J,mask:row.mask,
  ...result,all_excluded:true,whole_original_proved:false},null,2));
