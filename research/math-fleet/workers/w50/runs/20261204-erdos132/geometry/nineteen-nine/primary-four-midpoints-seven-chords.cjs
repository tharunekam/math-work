'use strict';

// Polynomials over Q in t = 2 cos(theta), represented by primitive integer gcds.
const trim = a => { while (a.length && a[a.length - 1] === 0n) a.pop(); return a; };
function add(a,b) { return trim(Array.from({length: Math.max(a.length,b.length)}, (_,i)=>(a[i]||0n)+(b[i]||0n))); }
const sc=(a,k)=>trim(a.map(x=>x*BigInt(k)));
const sub=(a,b)=>add(a,sc(b,-1));
function mul(a,b) {
  if (!a.length || !b.length) return [];
  const c=Array(a.length+b.length-1).fill(0n);
  a.forEach((x,i)=>b.forEach((y,j)=>{ c[i+j]+=x*y; }));
  return trim(c);
}
const sq=a=>mul(a,a);
function igcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n?-a:a; }
function primitive(a) {
  if (!a.length) return [];
  const d=a.reduce(igcd,0n)*(a[a.length-1]<0n?-1n:1n);
  return a.map(x=>x/d);
}
function gcd(a,b) {
  a=primitive(a); b=primitive(b);
  while (b.length) {
    while (a.length>=b.length) {
      const offset=a.length-b.length, q=a[a.length-1], lc=b[b.length-1];
      a=primitive(sub(sc(a,lc),Array(offset).fill(0n).concat(sc(b,q))));
    }
    [a,b]=[b,a];
  }
  return a;
}
function quotient(a,b) {
  const q=Array(Math.max(0,a.length-b.length+1)).fill(0n);
  while (a.length>=b.length) {
    const k=a.length-b.length, c=a[a.length-1]/b[b.length-1];
    if (b[b.length-1]*c!==a[a.length-1]) throw Error('nonintegral exact quotient');
    q[k]=c; a=sub(a,Array(k).fill(0n).concat(sc(b,c)));
  }
  if (a.length) throw Error('inexact quotient');
  return primitive(trim(q));
}
function exclude(a,b) {
  if (!a.length) throw Error('nonzero isolation equation required');
  let d;
  while ((d=gcd(a,b)).length>1) a=quotient(a,d);
  return a;
}
const z=[0n,1n], one=[1n], four=[4n], two=[2n];
const A=[two,z], U=[one,z];
for (let j=2;j<=10;j++) {
  A.push(sub(mul(z,A[j-1]),A[j-2]));
  U.push(sub(mul(z,U[j-1]),U[j-2]));
}
function perms(a) { return a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(v=>[x,...v])):[[]]; }
function* signs(a, fix=false) {
  for (let m=0;m<2**(a.length-(fix?1:0));m++) yield a.map((v,i)=>sc(v,(m>>i)&1?-1:1));
}
const indices4=perms([0,1,2,3]);
function finiteHosts(n) {
  const result=[], seen=new Set();
  for (let b=1;b<n;b++) for (let c=b+1;c<n;c++) for (let d=c+1;d<n;d++) {
    const ex=[0,b,c,d], sig=ex.flatMap(k=>[1,-1].map(e=>ex.map(x=>(n+e*(x-k))%n).sort((a,b)=>a-b).join(','))).sort()[0];
    if (seen.has(sig)) continue;
    seen.add(sig);
    const diffs=new Set(ex.flatMap((x,i)=>ex.slice(i+1).map(y=>Math.min(y-x,n-(y-x)))));
    if (diffs.size!==3 || n%2===0 && diffs.has(n/2)) continue;
    result.push({name:'regular-'+(2*n)+'-'+ex.join('-'),ex,dir:[...diffs].sort((a,b)=>a-b),
      // Minimal polynomial of 2 cos(pi/n), n = 7, 8.
      field:n===7?[1n,-2n,-1n,1n]:[2n,0n,-4n,0n,1n]});
  }
  return result;
}
function solve(chart) {
  const {ex,dir,field}=chart, cosine=dir.map(j=>A[j]);
  const bad=[sub(sq(z),four), ...cosine,...cosine.map(v=>sub(sq(v),four)),
    ...cosine.flatMap((v,i)=>cosine.slice(i+1).map(w=>sub(sq(v),sq(w))))];
  const e=ex[1], den=U[e-1], den2=sq(den), prev=k=>k<2?[]:U[k-2];
  bad.push(den);
  const res={chart:chart.name,axes:ex,magnitudes:dir,single:{inputs:0,angle:0,assignments:0,solutions:{}},double:{inputs:0,angle:0,assignments:0,solutions:{}}};
  function test(mode,delta,angles,heights) {
    const out=res[mode]; out.inputs++;
    let f=angles.reduce((p,q)=>gcd(p,q),field);
    if (f.length<2) return;
    for (const b of bad.concat([delta])) { f=exclude(f,b); if(f.length<2)return; }
    out.angle++;
    for (const order of indices4) for(const h of signs(order.map(j=>heights[j]),true)) {
      // h_j = 4 z_obs · u_j. Its simultaneous sign is free under z_obs ↦ -z_obs.
      out.assignments++;
      const h0=h[0], y=add(h[1],mul(prev(e),h0)), dx=mul(den,h0);
      let g=f;
      for(let i=2;i<4 && g.length>1;i++) {
        const k=ex[i];
        g=gcd(g,sub(mul(den,add(h[i],mul(prev(k),h0))),mul(U[k-1],y)));
      }
      if (g.length<2) continue;
      const norm=sub(add(sq(dx),sq(y)),mul(z,mul(dx,y)));
      g=gcd(g,sub(norm,mul(den2,mul(sub(four,sq(z)),add(four,sc(delta,2))))));
      if(g.length>1){const key=g.map(String).join(',');out.solutions[key]=(out.solutions[key]||0)+1;}
    }
  }
  for(const perm of perms(cosine)) for(const signed of signs(perm)) {
    const [a,b,c]=signed;
    test('single',a,[sub(b,sc(a,2)),sub(c,sc(a,3))],[1,3,5,7].map(k=>sc(a,k)));
    const delta=sub(b,a);
    test('double',delta,[sub(add(a,c),sc(b,2))],[a,b,c,add(c,delta)].map(v=>sub(delta,sc(v,2))));
  }
  return res;
}
function run() {
  return [{name:'four-consecutive-axes',ex:[0,1,2,3],dir:[1,2,3],field:[]},...finiteHosts(7),...finiteHosts(8)].map(solve);
}
if(require.main===module) process.stdout.write(JSON.stringify(run(),null,2)+'\n');
module.exports={run,solve,finiteHosts,polynomial:{add,sub,sc,mul,sq,gcd,quotient,exclude,A,U,z,one,two,four}};
