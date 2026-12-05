'use strict';
// Run with node verify_translated_rank_transport.js.
let state = 0x4ce029b7;
function next(n) {
  state = (Math.imul(1664525, state) + 1013904223) >>> 0;
  return state % n;
}
function isB3(vertices) {
  const tri = new Set();
  for (let i=0;i<vertices.length;i++) for (let j=i;j<vertices.length;j++) {
    for (let k=j;k<vertices.length;k++) {
      const v=vertices[i]+vertices[j]+vertices[k];
      if (tri.has(v)) return false;
      tri.add(v);
    }
  }
  return true;
}
function pairLabels(a) {
  const p=[];
  for(let i=0;i<a.length;i++) for (let j=i;j<a.length;j++) p.push(a[i]+a[j]);
  return p.sort((x,y)=>x-y);
}
let strips=0, transports=0, lists=0, strongest=0;
for (let trial=0;trial<58;trial++) {
  let a=[next(5)];
  for(let i=0;i<1000 && a.length<8;i++) {
    const v=next(540);
    const proposal=a.concat(v).sort((x,y)=>x-y);
    if(isB3(proposal)) a=proposal;
  }
  if(a.length<5) throw Error('short B3 example');
  lists++;
  const p=pairLabels(a);
  const u=a.filter((_,i)=>i%3!==trial%3), v=a.filter((_,i)=>i%4!==trial%4);
  for(let signCenter=-42; signCenter<=42;signCenter++) {
    const b2=signCenter%3===0?-2*a[next(a.length)]:signCenter*17+next(2);
    for(const h2 of [0,1,2,5,10,27,80,183]) {
      let total=0, proper=0;
      for(const x of u) for(const y of v) for(const z of a) {
        if(Math.abs(2*(x+y-z)+b2)<=h2) {
          total++;
          if(z!==x && z!==y) proper++;
        }
      }
      const residual=x=>Math.abs(2*x+b2)<=h2;
      const correction=u.length*v.filter(residual).length + v.length*u.filter(residual).length;
      if(proper>2*(h2+1) || total>2*(h2+1)+correction) throw Error('translated strip');
      strongest=Math.max(strongest,proper); strips++;
    }
  }
  for(let sample=0;sample<90;sample++) {
    const intervals=[];
    let start=next(20);
    for(let i=0;i<8+next(8);i++) {
      const length=1+next(90);
      intervals.push([length,p.filter(x=>start<=x && x<start+length).length]);
      start+=length+next(40);
    }
    const H=1+next(73), t=a.length;
    let n=0n, d=1n, M=0, L=0;
    for(const [g,c] of intervals) {
      const den=BigInt(g+H);
      n=n*den+BigInt(c*c)*d; d*=den;
      M+=c; L+=g;
    }
    if(n*BigInt(H)>d*BigInt(t*(t+1)+4*t*H)) throw Error('strong transport');
    if(M*M>3*intervals.length*M+6*t*L) throw Error('selected transport');
    transports++;
  }
}
console.log(JSON.stringify({lists,strips,transports,largestProperStrip:strongest}));
