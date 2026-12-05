import {createHash} from 'node:crypto';
import {cycleMasks, orbitEnvelope} from './orbit_envelopes.mjs';

const targets=[[338,-416,328],[0,260,40],[338,-286,248],[338,-676,588],[0,390,-140]];
const records=new Map();
let comparisons=0;
function collect(coefficients,target,l,h){
  ++comparisons;
  const piece=targets.findIndex(t=>t.every((c,i)=>c===target[i]));
  if(piece<0 || !l.q || !h.q) throw Error('unexpected coefficient or interval');
  const key=JSON.stringify([piece,coefficients,l.key,h.key]);
  if(records.has(key))return;
  const [a,b,c]=coefficients.map((v,i)=>BigInt(v-target[i]));
  const [p,q,r,s]=[l.p,l.q,h.p,h.q];
  const left=a*q*q+b*p*q+c*p*p;
  const mid=2n*a*q*s+b*(p*s+r*q)+2n*c*p*r;
  const right=a*s*s+b*r*s+c*r*r;
  if(left<0n || mid<0n || right<0n) throw Error('negative Bernstein control');
  records.set(key,[piece,...coefficients,...[p,q,r,s,left,mid,right].map(Number)]);
}
for(const c of cycleMasks())orbitEnvelope(c,collect);
const rows=[...records.values()].sort((a,b)=>{
  for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];
  return 0;
});
const text=rows.map(row=>row.join(' ')+'\n').join('');
if(comparisons!==169408 || rows.length!==6197 ||
    createHash('sha256').update(text).digest('hex')!=='1549a016a62899e4f433e19fa4bc976214700dac91e5c196069338ead82cb520')
  throw Error('unexpected coefficient census');
process.stdout.write(text);
