// Literal cyclic supports, target edge preservation, saturation and local energies.
import assert from 'node:assert/strict';

function cyclicEdge(k, x, y) {
  const step = Math.abs(x - y);
  const dist = Math.min(step, 6*k - step);
  return k <= dist && dist < 2*k;
}

function occupied(cols) {
  const k = cols.length, sites = [];
  for (let r=0; r<k; r++) for (let a=0; a<6; a++)
    if (cols[r] & (1<<a)) sites.push(a*k+r);
  return sites;
}

function translate(cols, shift) {
  const k=cols.length, result=Array(k).fill(0);
  for (const x of occupied(cols)) {
    const y=(x+shift+6*k)%(6*k);
    result[y%k] |= 1<<Math.floor(y/k);
  }
  return result;
}

function word(mask) {
  assert(mask !== 63);
  const anchor=Array.from({length:6},(_,a)=>a).find(a=>!(mask & (1<<a)));
  const order=[];
  for(let t=1;t<=5;t++) {
    const a=(anchor+t)%6;
    if(mask & (1<<a)) order.push(a);
  }
  return order;
}

function isSaturated(cols) {
  const sites=occupied(cols), k=cols.length;
  const neighbours=sites.map(x=>sites.filter(y=>cyclicEdge(k,x,y)));
  for (let j=0;j<sites.length;j++) for(let h=0;h<j;h++)
    if(!cyclicEdge(k,sites[j],sites[h]) && !neighbours[j].some(z=>cyclicEdge(k,sites[h],z))) return false;
  return true;
}

function predictedSaturation(raw) {
  const cols=translate(raw,-raw.indexOf(63)), k=cols.length, sites=occupied(cols);
  let last=null;
  for(let r=0;r<k;r++) {
    const mask=cols[r], has=a=>Boolean(mask & (1<<(a%6)));
    if(mask===63) {
      last=null;
      for(let i=0;i<3;i++)
        if(!sites.some(x=>x%k!==r && cyclicEdge(k,i*k+r,x))) return false;
      continue;
    }
    for(let a=0;a<6;a++) if(has(a)&&!has(a+1)&&has(a+2)) return false;
    for(const a of word(mask)) {
      const p=a%3;
      if(last!==null && p!==last && p!==(last+1)%3) return false;
      last=p;
    }
  }
  return true;
}

function verifyEmbedding(raw) {
  const k=raw.length, full=raw.indexOf(63);
  const cols=full<0?raw:translate(raw,k-1-full);
  const q=occupied(cols).length-(full<0?0:6), d=Math.max(2,q+1), core=3*d-1;
  const target=new Map();
  let next=0;
  for(let r=0;r<k;r++) {
    if(cols[r]===63) {
      assert.equal(r,k-1);
      for(let a=0;a<6;a++) target.set(a*k+r,core+(a+5)%6);
    } else {
      for(const a of word(cols[r])) {
        while(next%3!==a%3) next++;
        assert(next<core);
        target.set(a*k+r,next++);
      }
    }
  }
  function targetEdge(x,y) {
    if(x>y) return targetEdge(y,x);
    if(y<core) return x<y && (x+1)%3===y%3;
    if(x<core) return x%3===(y-core)%3;
    return (y-x===1 || y-x===5);
  }
  const sites=occupied(cols);
  for(let j=0;j<sites.length;j++) for(let h=0;h<j;h++)
    if(cyclicEdge(k,sites[j],sites[h])) assert(targetEdge(target.get(sites[j]),target.get(sites[h])));
}

let maps=0, supportTests=0, saturated=0, energyTests=0;
function check(cols) {
  const full=cols.filter(v=>v===63).length;
  if(full<=1) {verifyEmbedding(cols);maps++;}
  if(full) {
    const actual=isSaturated(cols);
    assert.equal(predictedSaturation(cols),actual,JSON.stringify(cols));
    supportTests++; saturated+=Number(actual);
  }
}
for(let a=0;a<64;a++) {
  check([a]);
  for(let b=0;b<64;b++) {
    check([a,b]);
    for(let r=0;r<3;r++) {
      const cols=[a,b]; cols.splice(r,0,63); check(cols);
    }
  }
}
let state=113;
function random(n) {
  state=(Math.imul(state,1664525)+1013904223)>>>0;
  return Math.floor((state/4294967296)*n);
}
for(let j=0;j<2500;j++) {
  const k=3+random(16), cols=Array.from({length:k},()=>random(63));
  if(j%3!==0) cols[random(k)]=63;
  if(j%3===2) cols[random(k)]=63;
  check(cols);
}
for(let a=0;a<=3;a++) for(let b=0;b<=3;b++) for(let c=0;c<=3;c++) {
  const m=[a,b,c].map(x=>2*x);
  for(let x=0;x<=m[0];x++) for(let y=0;y<=m[1];y++) for(let z=0;z<=m[2];z++) {
    const pick=[x,y,z], h=pick.map((v,i)=>Math.min(v,m[i]-v));
    const sides=pick.map((v,i)=>Array.from({length:m[i]/2+1},(_,j)=>j).filter(j=>0<=v-j && v-j<=m[i]/2));
    let best=Infinity;
    for(const u of sides[0]) for(const v of sides[1]) for(const w of sides[2]) {
      const left=[u,v,w], right=pick.map((s,i)=>s-left[i]);
      const literal=[left[0],right[1],left[2],right[0],left[1],right[2]];
      best=Math.min(best,literal.reduce((s,v,i)=>s+v*literal[(i+1)%6],0));
    }
    assert.equal(2*best,x*y+x*z+y*z-h[0]*h[1]-h[0]*h[2]-h[1]*h[2]);
    energyTests++;
  }
}
console.log(JSON.stringify({maps,supportTests,saturated,energyTests}));
