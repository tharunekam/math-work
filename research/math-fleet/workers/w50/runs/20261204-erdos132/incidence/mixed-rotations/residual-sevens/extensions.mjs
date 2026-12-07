import {cyclotomic} from '../../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs';
import {splitField} from '../split-field.mjs';
import {fastInverse} from '../rank-one-towers/chart.mjs';

function residualExtension(words,K,p,g){
  const mod=n=>((n%p)+p)%p, power=(x,n)=>{let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*x%p;x=x*x%p}return r};
  const roots=[1];for(let i=1;i<30;i++)roots.push(roots[i-1]*g%p);
  if(power(g,30)!==1||[2,3,5].some(q=>power(g,30/q)===1))throw Error('bad split root');
  function residue(x){let r=0;for(let j=0;j<x.v.length;j++)r=mod(r+Number(x.v[j]%BigInt(p))*roots[j]);const den=Number(x.d%BigInt(p));if(!den)throw Error('bad denominator');return r*power(den,p-2)%p}
  const stars=words.map(js=>js.reduce((x,j)=>K.add(x,K.z(j)),K.zero)),bar=x=>K.sigma(x,-1);
  const pins=stars.map(x=>({x,y:bar(x),n:K.abs2(x),r:residue(x),s:residue(bar(x))}));
  const older=new Map(),neighbors=[],witness=[];
  for(let i=1;i<7;i++)for(let j=0;j<i;j++){const z=K.sub(stars[i],stars[j]),q=K.abs2(z);older.set(K.key(q),q);if(K.rootKeys.has(K.key(z)))neighbors.push([j,i]);const d=K.div(z,bar(z));if(!K.rootKeys.has(K.key(d)))witness.push({edge:[j,i],norm:K.U.reduce((a,k)=>K.mul(a,K.sigma(z,k)),K.one).v[0].toString(),direction:d});}
  const ls=[...older.values()],lsmod=new Set(ls.map(residue)),delta=new Map();for(const x of ls)for(const y of ls){const z=K.sub(x,y);delta.set(K.key(z),z)}if(lsmod.size!==ls.length)throw Error('old label collision');
  const offsets=[...delta.values()],offsetResidues=new Set(offsets.map(residue));if(offsetResidues.size!==offsets.length)throw Error('offset collision');
  const families=[];let cover=7;
  for(let i=1;i<7;i++)for(let j=0;j<i;j++){
    const b=K.sub(pins[j].x,pins[i].x),a=bar(b),off=K.sub(pins[j].n,pins[i].n), ar=residue(a),br=residue(b);
    const heights=new Set(pins.map(v=>K.key(K.sub(K.mul(a,v.x),K.mul(b,v.y)))));cover=Math.min(cover,heights.size);
    const lines=offsets.map(d=>{const c=K.add(off,d);return {c,r:residue(c)}});
    families.push({a,b,ar,br,lines});
  }
  if(cover<4)throw Error('parallel covering argument unavailable');
  const body=new Map(),fixed=new Set(stars.map(K.key));let tested=0,modular=0;
  for(let i=1;i<families.length;i++)for(let j=0;j<i;j++){
    const f=families[i],h=families[j],det=K.sub(K.mul(f.a,h.b),K.mul(h.a,f.b)),dr=mod(f.ar*h.br-h.ar*f.br);
    if(K.eq(det,K.zero)){if(dr)throw Error('determinant');continue}if(!dr)throw Error('unlucky split prime');
    const id=power(dr,p-2),ex=K.inv(det);
    for(const v of f.lines)for(const w of h.lines){
      const r=mod(f.br*w.r-v.r*h.br),x=mod(-r*id),y=mod((f.ar*w.r-v.r*h.ar)%p*id);tested++;let first=-1,second=-1,pass=true;
      for(const pin of pins){const t=mod((x-pin.r)*(y-pin.s));if(lsmod.has(t)||t===first||t===second)continue;if(first===-1)first=t;else if(second===-1)second=t;else{pass=false;break}}
      if(!pass)continue;modular++;
      const z=K.mul(K.sub(K.mul(v.c,h.b),K.mul(w.c,f.b)),ex),key=K.key(z);
      if(fixed.has(key)||body.has(key))continue;
      if(residue(z)!==x||residue(bar(z))!==y)throw Error('split lift');
      const fresh=new Set(pins.map(pin=>K.key(K.abs2(K.sub(z,pin.x)))).filter(k=>!older.has(k)));
      body.set(key,{z,labels:[...fresh].sort()});
    }
  }
  const sites=[...body.values()].filter(o=>o.labels.length<=2);const by=new Map();for(const o of sites)for(const k of o.labels)by.set(k,(by.get(k)||0)+1);
  const pairs=new Map(),singles=new Map();let free=0;for(const o of sites){if(!o.labels.length)free++;else if(o.labels.length===1)singles.set(o.labels[0],(singles.get(o.labels[0])||0)+1);else{const kk=o.labels.join(':');pairs.set(kk,(pairs.get(kk)||0)+1)}}
  const counts=[...singles.values()].sort((a,b)=>b-a),one=free+(counts[0]||0);let two=one+(counts[1]||0);for(const [key,v] of pairs){const [a,b]=key.split(':');two=Math.max(two,free+v+(singles.get(a)||0)+(singles.get(b)||0))}
  const sqrt5=K.add(K.one,K.mul(K.cn(2),K.add(K.z(6),K.z(-6)))),rt=K.add(K.one,K.mul(K.cn(2),K.z(10))),t=K.add(K.one,K.mul(sqrt5,rt)),gen=K.rat(t.v,4n*t.d);
  const ids=witness.map(w=>{const a=K.mul(w.direction,gen),j=Array.from({length:30},(_,i)=>i).find(i=>K.eq(a,K.z(i)));if(j===undefined||w.norm!=='16')throw Error('direction coset');return {edge:w.edge,norm:w.norm,exponent:j}});
  return {words,p,g,unitEdges:neighbors,nonunitPairs:ids,oldLengths:ls.length,parallelLines:cover,differences:offsets.length,modularLineIntersections:tested,modularHits:modular,distinctExactCandidates:sites.length,extraAtZeroNewLengths:free,extraAtMostOneNewLength:one,extraAtMostTwoNewLengths:two};
}
const words=[[[],[0],[1],[5],[1,12],[0,1,12],[0,12]],[[],[0],[1],[5],[1,12],[0,1,12],[0,1,20,12]],[[],[0],[2],[5],[2,21],[2,5,21],[15,2,5,21]],[[],[0],[2],[5],[2,21],[2,5,21],[5,21]]];
const K=fastInverse(cyclotomic(30)), S=splitField(30,20);
console.log(JSON.stringify(words.map(w=>residualExtension(w,K,S.p,S.g)),null,2));
