'use strict';

function check(ok, message) {
  if (!ok) throw Error(message);
}

function parity(x) {
  let a = 0;
  for (; x; x &= x - 1) a ^= 1;
  return a;
}

function rank(rows) {
  const pivots = new Map();
  for (let x of rows) {
    while (x) {
      const j = 31 - Math.clz32(x);
      if (!pivots.has(j)) { pivots.set(j, x); break; }
      x ^= pivots.get(j);
    }
  }
  return pivots.size;
}

function characterChecks() {
  let tuples = 0, characters = 0;
  for (let m = 1; m <= 2; m++) for (let s = 1; s <= 4; s++) {
    const n = 1 << (2*m), mask = (1 << m)-1;
    const edges = [];
    for (let i = 0; i < s; i++) for (let j = i+1; j < s; j++) edges.push([i,j]);
    const hist = Array(1 << edges.length).fill(0);
    for (let code = 0; code < n ** s; code++) {
      const a = Array.from({length:s}, (_,i) => Math.floor(code/n**i)%n);
      let z = 0;
      edges.forEach(([i,j],h) => {
        z |= parity(((a[i]&mask) & (a[j]>>m)) ^ ((a[j]&mask) & (a[i]>>m))) << h;
      });
      hist[z]++; tuples++;
    }
    for (let u = 0; u < hist.length; u++) {
      const rows = Array(s).fill(0);
      edges.forEach(([i,j],h) => { if ((u>>h)&1) { rows[i] |= 1<<j; rows[j] |= 1<<i; } });
      const sum = hist.reduce((z,histogram,p) => z+(parity(p&u) ? -histogram : histogram),0);
      check(sum*(2**(m*rank(rows)))===n**s, 'symplectic Fourier character');
      characters++;
    }
  }
  return {tuples, characters};
}

function cellChecks() {
  let cells = 0, assignments = 0, outputs = 0;
  for (let o=0;o<=3;o++) for (let p=0;p<=3;p++) {
    for (let f=0;f<=3;f++) for (let g=0;g<=3;g++) {
      if (!(o+f) || !(p+g)) continue;
      const image = new Set();
      for (let bits=0;bits<2**(f+g);bits++) {
        let word='';
        for (let i=0;i<o+f;i++) for (let j=0;j<p+g;j++) {
          if (i<o && j<p) continue;
          const x=i<o ? 0 : ((bits>>(i-o))&1);
          const y=j<p ? 0 : ((bits>>(f+j-p))&1);
          word+=String(x^y);
        }
        image.add(word); assignments++;
      }
      const bits=(o+f)*(p+g)-o*p;
      const achieved=Math.log2(image.size);
      check(achieved===f+g-(o+p===0 ? 1 : 0), 'cell rank');
      const oldPenalty=(o+p===0 ? 0 : o+p-1-o*p);
      check(bits-achieved===(o+f-1)*(p+g-1)+oldPenalty, 'cell deficiency');
      cells++; outputs+=image.size;
    }
  }
  return {cells, assignments, outputs};
}

function panelChecks() {
  let state=1, cases=0, cells=0;
  function next(n) {
    state = (Math.imul(1664525,state)+1013904223)>>>0;
    return Math.floor(state/4294967296*n);
  }
  for (let k=2;k<=22;k++) for (let trial=0;trial<500;trial++) {
    const b=2+next(4), n=1+next(k), layers=Array.from({length:n},()=>next(b));
    const v=next(n+1);
    let extra=0,totalRepeats=0,totalBase=0;
    for (let i=0;i<b;i++) for (let j=i+1;j<b;j++) {
      const keys=[new Map(),new Map()], sizes=[0,0], Q=1+next(8);
      layers.forEach((z,w)=>{
        if(z!==i && z!==j) return;
        const side=+(z===j), key=next(Q); sizes[side]++;
        const a=keys[side].get(key)||[0,0]; a[+(w>=v)]++;keys[side].set(key,a);
      });
      const r=sizes.map((s,h)=>s-keys[h].size);
      totalRepeats+=r[0]+r[1];totalBase+=r[0]*r[1];
      for(const [o] of keys[0].values()) for(const [p] of keys[1].values()) {
        cells++; if(o+p) extra+=Math.max(0,o+p-1-o*p);
      }
    }
    check(extra<=(n-v)*Math.min(totalRepeats,Math.max(0,v-1)), 'global old-repeat charge');
    check(4*totalBase<=Math.min(totalRepeats**2,n*totalRepeats), 'baseline repeat charge');
    cases++;
  }
  return {cases,cells};
}

function exponentChecks() {
  let checks=0, endpoints=0;
  for(let k=4;k<=320;k++) {
    const l=Math.floor(3*k/4);
    for(let v=1;v<=l;v++) {
      const f=s=>-2*k*v+2*v*(v-1)+4*(l-v)*Math.min(s,v-1)-k*s+Math.min(s*s,l*s);
      const a=f(0),b=f(v-1),c=f(l);
      check(a<=-2*(k-l)*v, 'zero endpoint');
      check(b<=-2*k-v*v+1,'middle endpoint');
      check(2*c<=(2*l-k)**2-2*(k-l)*l, 'right endpoint');
      endpoints+=3;
      for(let s=0;s<=2*k;s++) {
        check(f(s)<=Math.max(a,b,c),'piecewise convex bound'); checks++;
      }
    }
  }
  return {checks,endpoints};
}

const result={symplectic_gram:characterChecks(),conditional_cells:cellChecks(),global_charge:panelChecks(),collision_exponent:exponentChecks()};
console.log(JSON.stringify(result,null,2));
