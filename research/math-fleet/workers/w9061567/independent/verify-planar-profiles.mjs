// Run with standard Node: node verify-planar-profiles.mjs planar-profiles.json
import {readFileSync} from 'node:fs';

function subsets(points, k) {
  if (k === 0) return [[]];
  return points.flatMap((a,i) => subsets(points.slice(i+1),k-1).map(v => [a,...v]));
}
function requireThat(ok, message) { if (!ok) throw Error(message); }

const points = Array.from({length:16}, (_,i)=>i);
const sets = Array.from({length:7}, (_,k)=>subsets(points,k));
const triples = sets[3];
const pins = [[6,7,8,true],[7,8,9,true],[5,6,7,false],[8,9,10,false],
  [2,3,4,false],[11,12,13,true],[7,8,10,false],[4,5,6,true]];
const records = JSON.parse(readFileSync(process.argv[2],"utf8"));
for (const {span,mode,x,y} of records) {
  requireThat(x.length===16 && y.length===16 && [...x,...y].every(Number.isSafeInteger), 'coordinate value');
  requireThat(x.every((a,i)=>i===0||x[i-1]<a),'x order');
  const signs = new Map();
  for (const [a,b,c] of triples) {
    const det = BigInt(x[b]-x[a])*BigInt(y[c]-y[a])-BigInt(x[c]-x[a])*BigInt(y[b]-y[a]);
    requireThat(det!==0n,'collinear triple');
    signs.set(256*a+16*b+c,det>0n);
  }
  const g = ([a,b,c]) => signs.get(256*a+16*b+c);
  requireThat(pins.every(([a,b,c,t])=>g([a,b,c])===t),'fixed sign');
  for (const s of sets[4]) {
    const v=subsets(s,3).map(g);
    requireThat(v.slice(1).filter((t,i)=>t!==v[i]).length<=1,'packet');
  }
  const monochrome = (s,t) => subsets(s,3).every(q=>g(q)===t);
  requireThat(!sets[5].some(s=>monochrome(s,true)),'true five-set');
  requireThat(sets[5].some(s=>monochrome(s,false)),'missing false five-set');
  requireThat(!sets[6].some(s=>monochrome(s,false)),'false six-set');
  const chains = new Set();
  for (const k of [3,4,5]) for (const s of sets[k]) {
    const v=Array.from({length:k-2},(_,i)=>g(s.slice(i,i+3)));
    if (v.every(t=>t===v[0])) chains.add([s[0],s.at(-1),k,Number(v[0])].join());
  }
  const witnesses=[];
  for (const [a,b] of sets[2]) for (const [k,m] of [[4,4],[5,3]]) {
    if (chains.has([a,b,k,0].join()) && chains.has([a,b,m,1].join())) witnesses.push([a,b,k,m]);
  }
  requireThat(witnesses.length>0 && witnesses.every(([a,b,k,m])=>b-a===span && 10*k+m===mode),'unexpected joined witness');
  console.log(JSON.stringify({span,mode,witnesses}));
}
