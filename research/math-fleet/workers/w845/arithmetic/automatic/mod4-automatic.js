'use strict';
const {representation} = require('./digit-flatness.js');

function taps(m) {
  let p=1n;
  for(let k=2;k<=m;++k) p ^= p<<BigInt(k);
  const support=[];
  for(let d=0;p!==0n;++d, p>>=1n) if((p&1n)!==0n) support.push(d);
  return support;
}

function firstFromPrefix(m, sigma, target) {
  if(sigma.length!==target.length || !sigma.length) throw Error('prefix lengths');
  const h=taps(m);
  const half=sigma.map((p,n)=>{
    const d=BigInt(p)-BigInt(target[n]);
    if(d%2n!==0n) throw Error('incompatible target parity at '+n);
    return Number((d/2n)&1n);
  });
  return half.map((_,n)=>1-2*h.reduce((u,s)=>s<=n ? u^half[n-s] : u,0));
}

// Finite output machines read least significant digits first.
// value[q] is the output at the empty input/remaining index 0.
function explore(start, base, key, value, step, limit) {
  const states=[], ids=new Map(), output=[], next=[];
  function add(s) {
    const k=key(s);
    if(!ids.has(k)) {
      if(states.length===limit) throw Error('incomplete: state budget '+limit);
      ids.set(k,states.length); states.push(s);
    }
    return ids.get(k);
  }
  add(start);
  for(let i=0;i<states.length;++i) {
    const s=states[i];
    output.push(value(s));
    next.push(Array.from({length:base},(_,d)=>add(step(s,d))));
  }
  return {base,start:0,value:output,next};
}

// Computes (P Q)[n] mod 4, where P=1/(1-X) and Q uses rows 2 through m.
function sigmaMachine(base, otherRows, limit) {
  const plus={start:0,terminal:[1],digits:[Array.from({length:base},()=>[0,1])]};
  const {mat,initial,dim}=representation(base,[plus,...otherRows]);
  const mats=mat.map(t=>t.map(row=>row.map(x=>Number(x&3n))));
  const v0=initial.map(x=>Number(x&3n)), e=Array(dim).fill(0);e[0]=1;
  return explore(e,base,a=>a.join(''),
    a=>a.reduce((s,x,i)=>(s+x*v0[i])&3,0),
    (a,d)=>{
      const v=Array(dim).fill(0);
      for(let i=0;i<dim;++i) if(a[i])
        for(let j=0;j<dim;++j) v[j]=(v[j]+a[i]*mats[d][i][j])&3;
      return v;
    },limit);
}

function validateTarget(base, target) {
  const ids=target.value.length;
  if(base!==target.base || !Number.isSafeInteger(target.start) || target.start<0 ||
     target.start>=ids || target.next.length!==ids || target.value[target.start]!==1)
    throw Error('target start');
  for(let q=0;q<ids;++q) {
    if(![-1,0,1].includes(target.value[q]) || target.next[q].length!==base ||
       target.next[q].some(u=>!Number.isSafeInteger(u)||u<0||u>=ids) ||
       target.value[q]!==target.value[target.next[q][0]]) throw Error('target digit machine');
  }
}


function minimize(machine) {
  let labels=machine.value.map(v=>v+1), oldCount=new Set(labels).size;
  for(;;) {
    const ids=new Map();
    const refined=machine.next.map((children,q)=>{
      const token=[machine.value[q],...children.map(r=>labels[r])].join(',');
      if(!ids.has(token)) ids.set(token,ids.size);
      return ids.get(token);
    });
    if(ids.size===oldCount) {
      const n=ids.size, value=Array(n), next=Array(n);
      refined.forEach((q,i)=>{value[q]=machine.value[i];next[q]=machine.next[i].map(r=>refined[r]);});
      return {base:machine.base,start:refined[machine.start],value,next};
    }
    labels=refined;oldCount=ids.size;
  }
}

function compile(base, otherRows, target, limit=50000) {
  validateTarget(base,target);
  if(!Number.isSafeInteger(limit)||limit<1) throw Error('expected a positive state budget');
  const sigma=sigmaMachine(base,otherRows,limit);
  const half=explore([sigma.start,target.start],base,v=>v.join(','),
    ([p,c])=>{
      const v=(sigma.value[p]-target.value[c])&3;
      if(v&1) throw Error('target disagrees with required partition parity');
      return v>>1;
    },([p,c],d)=>[sigma.next[p][d],target.next[c][d]],limit);
  const shifts=taps(1+otherRows.length), stride=1+shifts[shifts.length-1];
  if(!Number.isSafeInteger(half.value.length*stride)) throw Error('index too large');
  // A member q*stride+h represents half_q(n-h), extended by zero at negative n.
  // Repeated members cancel over F2.
  const out=explore(shifts.slice(),base,s=>s.join(','),
    s=>1-2*s.reduce((v,key)=> key%stride===0 ? v^half.value[Math.floor(key/stride)] : v,0),
    (s,d)=>{
      const acc=new Set();
      for(const key of s) {
        const h=key%stride, q=Math.floor(key/stride);
        const small=((d-h)%base+base)%base;
        const shift=(h-d+small)/base;
        const next=half.next[q][small]*stride+shift;
        if(acc.has(next)) acc.delete(next); else acc.add(next);
      }
      return [...acc].sort((a,b)=>a-b);
    },limit);
  if(out.value[0]!==1) throw Error('bad first-row constant');
  const minimal=minimize(out);
  const row={start:minimal.start,terminal:minimal.value,digits:minimal.next.map(entries=>entries.map(q=>[q,1]))};
  return {row,counts:{mod4:sigma.value.length,half:half.value.length,first:out.value.length,
    minimalFirst:minimal.value.length},taps:shifts};
}

function periodicTarget(base, word, limit=50000) {
  if(!word.length || !Number.isSafeInteger(base)||base<2) throw Error('period');
  return explore(word,base,v=>v.join(','),v=>v[0],
    (v,d)=>v.map((_,r)=>v[(base*r+d)%v.length]),limit);
}
module.exports={taps, firstFromPrefix, sigmaMachine, periodicTarget, compile};
