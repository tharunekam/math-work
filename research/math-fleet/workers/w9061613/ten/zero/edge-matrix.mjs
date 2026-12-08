import {scanRows} from '../../nine/row-scan.mjs';
import {readFileSync} from 'node:fs';
function matrixLayer(d,P,trans,profiles,scanRows){
 const scan=scanRows(d),base=2**(d+2),low=2**d-1;
 const nextCache=new Map,initialCache=new Map;
 function key(P){return P.filter(p=>p[1]<d).map(p=>p.join(',')).sort().join(';');}
 function next(S,h){const W=new Set;for(const v of S){
   const k=v+base*base*h;let arr=nextCache.get(k);
   if(!arr){arr=[...scan(v,h)];if(nextCache.size<170000)nextCache.set(k,arr);}
   for(const t of arr)W.add(t);
 }return W;}
 function init(i){const k=key(P[i]);if(!initialCache.has(k)){
  let Z=new Set([0]);for(let x=0;x<15;x++){let h=0;
   for(const [u,v]of P[i])if(u===x&&v<d)h|=1<<v;
   Z=next(Z,h);
  }initialCache.set(k,Z);
 }return initialCache.get(k);}
 function partners(S){const out=new Set;for(const q of S){const x=Math.floor(q/base),y=q%base;
   for(let i=0;i<4;i++)for(let j=0;j<4;j++){const a=(low&~y)|(i<<d),b=(low&~x)|(j<<d);
    if(!(a&y)&&!(b&x))out.add(a*base+b);}
 }return out;}
 const edges=q=>[[q[0],q[2]],[q[1],q[3]],[trans[q[0]],trans[q[1]]],[trans[q[2]],trans[q[3]]]];
 const lookup=new Map;for(const q of profiles)for(const [a,b]of edges(q)){let v=a,w=b;
  if((v<576&&w>=576)||((v<576)===(w<576)&&v>w))[v,w]=[w,v];
  if(!lookup.has(v))lookup.set(v,new Set);lookup.get(v).add(w);
 }
 const tests=[]; const meet=(A,B)=>{for(const v of A)if(B.has(v))return true;return false};
 for(const [a,others]of lookup){
  let s=init(a);for(let k=15;k<43;k++)s=next(s,0);const finite=partners(s);
  for(let k=43;k<73;k++)s=next(s,0);const tail=partners(s);
  let future=s;for(let k=73;k<79;k++)future=next(future,0);
  const recur=s.size===future.size&&[...future].every(q=>s.has(q));
  for(const b of others){const right=init(b),f=!meet(right,finite),t=recur&&!meet(right,tail);
    if(f||t)tests.push([a,b,f,t]);}
 }
 const labels=new Map(tests.map(([a,b,f,t])=>[Math.min(a,b)*580+Math.max(a,b),[f,t]]));
 const survivors=profiles.filter(q=>{const cover=[false,false];for(const [a,b]of edges(q)){
    const hit=labels.get(Math.min(a,b)*580+Math.max(a,b));if(hit){cover[0]||=hit[0];cover[1]||=hit[1];}}
    return !cover[0]||!cover[1];});
 return {d,tests,survivors};
}
const I=JSON.parse(readFileSync(new URL('./candidate-input.json',import.meta.url),'utf8'));
let rows=I.candidates;for(const d of [5,7,9,11,13,15]){const r=matrixLayer(d,I.patterns,I.transpose,rows,scanRows);rows=r.survivors;console.log(JSON.stringify(r));}
