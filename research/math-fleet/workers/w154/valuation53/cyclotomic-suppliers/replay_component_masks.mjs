// Independent replay with normalized powers advanced one exponent at a time.
// All mantissa and boundary comparisons use BigInt. Combined costs fit exact JS integers.
const powersOnly = process.argv.includes('--prime-powers');
const limit = 262144;
const grid = 1n << 144n;
const scale = 10n ** 12n;
const common = [3, 5, 7, 13, 127, 211, 421];
const bases = [
  [3301, 8191, 16381, 26407], [3391, 6781, 13567, 53887],
  [3391, 8191, 13567, 16381], [3391, 8191, 13567, 27127],
];
const profiles = [...bases, [...bases[1],107773], [...bases[1],131071],
  [...bases[2],131071], [...bases[2],430783], [...bases[2],524287], [...bases[3],53887]];
function fraction(n,d=1n) {
  n=BigInt(n); d=BigInt(d);
  let a=n,b=d;
  while (b!==0n) [a,b]=[b,a%b];
  return [n/a,d/a];
}
const times=(a,b)=>fraction(a[0]*b[0],a[1]*b[1]);
const inverse=a=>[a[1],a[0]];
const tail=fraction(3932160,3932159);
const centers=[fraction(5,4),fraction(4,5),fraction(16,13),fraction(13,16),fraction(1)];
let lo=grid, hi=grid, width=0n;
const values=[];
for (let t=0;t<=limit;t++) {
  values.push({t,lo,hi});
  if (hi-lo>width) width=hi-lo;
  lo*=53n; hi*=53n;
  const den=lo>=64n*grid?64n:32n;
  if (den===32n && hi>=64n*grid) throw Error("Ambiguous normalization");
  lo/=den; hi=(hi+den-1n)/den;
}
values.sort((a,b)=>a.lo<b.lo?-1:a.lo>b.lo?1:0);
function frontier(points) {
  points.sort((a,b)=>a[0]-b[0] || a[1]-b[1]);
  let best=Infinity;
  return points.filter(([,g])=>{
    if (g>=best) return false;
    best=g; return true;
  });
}
function window(center, room, kind, mint) {
  const even=kind===4;
  const min=even?center:times(center,inverse(tail));
  const max=kind===5?center:times(center,tail), high=times(max,room);
  if (4n*min[0]<=min[1] || high[0]>=4n*high[1]) throw Error("Shift range");
  const options=[];
  for (const shift of [fraction(1,4),fraction(1,2),fraction(1),fraction(2),fraction(4)]) {
    const l=times(min,shift), u=times(high,shift), v=times(max,shift);
    let i=0,j=values.length;
    while (i<j) {
      const m=(i+j)>>1;
      if ((values[m].lo+width)*l[1]<l[0]*grid) i=m+1; else j=m;
    }
    for (;i<values.length;i++) {
      const e=values[i];
      if (e.lo*u[1]>u[0]*grid) break;
      if (e.hi*l[1]<l[0]*grid || e.t<mint) continue;
      if (even && e.hi*l[1]===l[0]*grid) continue;
      if (e.lo*l[1]<l[0]*grid || e.hi*u[1]>u[0]*grid ||
          (even && e.lo*l[1]===l[0]*grid)) throw Error("Unresolved endpoint");
      const den=v[0]*grid;
      const gap=x=>x*v[1]<=den?0n:(x*v[1]-den)*scale/den;
      if (gap(e.lo)!==gap(e.hi)) throw Error("Unresolved floor");
      options.push([e.t,Number(gap(e.lo))]);
    }
  }
  return frontier(options);
}
function connected(primes) {
  const remaining=new Set(primes), result=[];
  for (const p of primes) {
    if (!remaining.delete(p)) continue;
    const component=[p];
    for (const q of component) {
      for (const r of remaining) {
        if ((q+1)%r!==0 && (r+1)%q!==0) continue;
        component.push(r); remaining.delete(r);
      }
    }
    if (!component.includes(5)) result.push(component);
  }
  return result;
}
function prepare(extra) {
  const primes=[...common,...extra], groups=connected(primes);
  const room=primes.reduce((w,p)=>times(w,fraction(p,p+1)),fraction(2));
  const cap=Number((room[0]-room[1])*scale/room[1]);
  const opts=[];
  for (let mask=0;mask<(1<<groups.length);mask++) {
    let weight=fraction(1), mint=0;
    for (let b=0;b<groups.length;b++) {
      if (!(mask & (1<<b))) continue;
      for (const p of groups[b]) {
        weight=times(weight,fraction(p+1,p));
        for (let z=p+1;z%53===0;z/=53) mint++;
      }
    }
    const types=powersOnly?[...centers,fraction(1)]:centers;
    opts.push(types.map((c,j)=>window(times(c,weight),room,j,j===5?Math.max(1,mint):mint)));
  }
  return {groups,cap,opts};
}
function solve(row,three,rank,additional=4) {
  const counts=three?[2**(rank-2)-1,2**(rank-2),2**(rank-2),2**(rank-2)-1]:
                       [2**(rank-1)-1,2**(rank-1),0,0];
  const idx=row.groups.findIndex(g=>g.includes(13));
  if (three && row.groups[idx].some(p=>p!==13 && p!==7)) return null;
  let states=new Map([[three?(1<<idx):0,[[0,0]]]]);
  const full=(1<<row.groups.length)-1;
  function append(j) {
    const next=new Map();
    for (const [used,f] of states) {
      const avail=full^used;
      for (let mask=avail;;mask=(mask-1)&avail) {
        const key=used|mask, pool=next.get(key)||[];
        for (const [t,g] of f) for (const [v,w] of row.opts[mask][j]) {
          if (t+v<=limit && g+w<=row.cap) pool.push([t+v,g+w]);
        }
        if (pool.length) next.set(key,pool);
        if (mask===0) break;
      }
    }
    for (const [key,points] of next) next.set(key,frontier(points));
    states=next;
  }
  for (let j=0;j<4;j++) for (let k=0;k<counts[j];k++) append(j);
  const minima=[];
  while (states.size) {
    let best=Infinity;
    for (const frontier of states.values()) best=Math.min(best,frontier[0][0]);
    minima.push(best); append(additional);
  }
  return minima;
}
const report=[];
for (let i=0;i<(powersOnly?4:profiles.length);i++) {
  const extra=profiles[i].slice().sort((a,b)=>a-b), row=prepare(extra);
  if (powersOnly) {
    report.push({extra,minima:solve(row,false,1,5)});
    continue;
  }
  for (const three of (i<4?[false,true]:[true])) {
    report.push({extra,three,minima:[2,3,4].map(r=>solve(row,three,r))});
  }
}
console.log(JSON.stringify(report,null,2));
