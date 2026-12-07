// Enumerate the affine tangent sections that a rank-five section of weight 49 would require.
const points=[];
for (let i=0;i<27;i++) points.push([i%3,Math.floor(i/3)%3,Math.floor(i/9)]);
function index(v) { return v[0]+3*v[1]+9*v[2]; }
const directions=points.flatMap((p,i)=>p.find(x=>x)!==1?[]:[i]);
const subtract=points.map(a=>points.map(b=>index(a.map((x,k)=>(3+x-b[k])%3))));
const third=points.map(a=>points.map(b=>index(a.map((x,k)=>(6-x-b[k])%3))));
const direction=points.map((_,a)=>points.map((__,b)=>{
  if (a===b) return -1;
  const diff=points[subtract[a][b]], scale=diff.find(x=>x);
  return directions.indexOf(index(diff.map(x=>x*scale%3)));
}));
const basis=[0,1,3,9];
const optional=points.flatMap((_,i)=>basis.includes(i)?[]:[i]);
function candidateMasks(k) {
  const B=basis.slice(), eligible=new Set();
  let total=0;
  function visit(start,mask) {
    if (B.length<k) {
      for (let i=start;i<=optional.length-(k-B.length);i++) {
        B.push(optional[i]);
        visit(i+1,mask|(1<<optional[i]));
        B.pop();
      }
      return;
    }
    total++;
    const left=new Uint8Array(13), right=new Uint8Array(27);
    for (let i=0;i<k;i++) for (let j=0;j<i;j++) {
      const a=B[i], b=B[j], c=third[a][b];
      if (!(mask&(1<<c))) {
        left[direction[a][b]]++;
        right[c]++;
      }
    }
    if (left.every(x=>x>=3) && right.filter(x=>x>=3).length>=13) eligible.add(mask);
  }
  visit(0,basis.reduce((mask,p)=>mask|(1<<p),0));
  return {total,eligible};
}
// Inverse coordinate maps for ordered vector bases of F3^3.
const inverse=new Map();
for (let a=1;a<27;a++) for (let b=1;b<27;b++) {
  if (a===b || third[a][b]===0) continue;
  for (let c=1;c<27;c++) {
    const map=new Uint8Array(27);
    let covered=0;
    for (let x=0;x<27;x++) {
      const coeff=points[x];
      const image=index(points[a].map((v,i)=>
        (coeff[0]*v+coeff[1]*points[b][i]+coeff[2]*points[c][i])%3));
      map[image]=x;
      covered|=1<<image;
    }
    if (covered===(1<<27)-1) inverse.set(a+27*b+729*c,map);
  }
}
if (inverse.size!==11232) throw Error("wrong linear group order");
function normalizedOrbit(mask) {
  const B=points.flatMap((_,i)=>mask&(1<<i)?[i]:[]), orbit=new Set();
  for (const origin of B) {
    const positions=B.map(x=>subtract[x][origin]);
    for (const a of positions) if (a) for (const b of positions) if (b)
      for (const c of positions) if (c) {
        const map=inverse.get(a+27*b+729*c);
        if (!map) continue;
        let image=0;
        for (const p of positions) image|=1<<map[p];
        orbit.add(image);
      }
  }
  return orbit;
}
function liftCounts(mask) {
  const B=basis.concat(points.flatMap((_,i)=>!basis.includes(i)&&(mask&(1<<i))?[i]:[]));
  const triples=[], pairs=[];
  for (let i=0;i<B.length;i++) for (let j=0;j<i;j++) {
    const a=B[i], b=B[j], c=third[a][b], z=B.indexOf(c);
    if (z>=0) {
      if (z<j) triples.push([i,j,z]);
    } else {
      const scale=points[subtract[a][b]].find(x=>x);
      pairs.push([i,j,direction[a][b],scale]);
    }
  }
  const trials=3**(B.length-4);
  let caps=0, allDirections=0;
  for (let assignment=0;assignment<trials;assignment++) {
    let value=assignment;
    const h=Array(B.length).fill(0);
    for (let j=4;j<h.length;j++) { h[j]=value%3; value=Math.floor(value/3); }
    if (triples.some(([i,j,k])=>(h[i]+h[j]+h[k])%3===0)) continue;
    caps++;
    const available=new Uint8Array(13);
    for (const [i,j,baseDirection,scale] of pairs)
      available[baseDirection]|=1<<((3+h[i]-h[j])*scale%3);
    if (available.every(bits=>bits===7)) allDirections++;
  }
  return {trials,caps,allDirections};
}
const expected=[[100947,0,0],[245157,0,0],[490314,129,1],[817190,15801,5],[1144066,15264,3]];
for (let k=10;k<=14;k++) {
  const {total,eligible}=candidateMasks(k);
  const raw=eligible.size, representatives=[];
  while (eligible.size) {
    const mask=eligible.values().next().value, orbit=normalizedOrbit(mask);
    for (const t of orbit) if (!eligible.delete(t)) throw Error("normalization missed a frame");
    const lifts=liftCounts(mask);
    if (lifts.allDirections) throw Error("unexcluded tangent lift");
    representatives.push({mask,orbit:orbit.size,...lifts});
  }
  const e=expected[k-10];
  if (total!==e[0] || raw!==e[1] || representatives.length!==e[2]) throw Error("census mismatch");
  console.log(JSON.stringify({affine_points:k,normalized_sets:total,screened:raw,representatives}));
}
