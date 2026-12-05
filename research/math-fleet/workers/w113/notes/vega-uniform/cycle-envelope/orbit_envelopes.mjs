import {fileURLToPath} from 'node:url';
import {resolve} from 'node:path';

export function orbitEnvelope(support, observe = null) {
  const rows=[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392];
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t}return a};
  function rational(p,q=1n){p=BigInt(p);q=BigInt(q);if(q===0n)throw Error("zero denominator");if(q<0n){p=-p;q=-q}const g=gcd(p,q);p/=g;q/=g;return {p,q,key:q===1n?String(p):p+"/"+q}}
  const ZERO=rational(0),ONE=rational(1);
  const sgn=x=>x<0n?-1:x>0n?1:0;
  function compareRootToFraction(root,r){const {a,b,c,branch}=root, side=2n*c*r.p+b*r.q, square=side*side-(b*b-4n*a*c)*r.q*r.q;return branch>0?(side<0n?1:-sgn(square)):(side>0n?-1:sgn(square))}
  function cmp(x,y){if(x.key===y.key)return 0;if(x.q&&y.q)return sgn(x.p*y.q-y.p*x.q);if(y.q)return compareRootToFraction(x,y);if(x.q)return -compareRootToFraction(y,x);
    let low=0n,den=1n;for(let d=0;d<400;d++){let m=rational(2n*low+1n,2n*den),c=compareRootToFraction(x,m),e=compareRootToFraction(y,m);if(c!==e)return c<e?-1:1;low=low*2n+(c>0?1n:0n);den*=2n}throw Error("cannot separate distinct algebraic roots")}
  function middle(l,h){let low=0n,den=1n;for(let k=0;k<400;k++){const m=rational(2n*low+1n,2n*den);const a=cmp(l,m),b=cmp(m,h);if(a<0&&b<0)return m;low=low*2n+(a>=0?1n:0n);den*=2n}throw Error("empty or unresolved interval")}
  function roots(co){let [a,b,c]=co.map(BigInt);if(c===0n)return b?[rational(-a,b)]:[];let g=gcd(gcd(a,b),c);if(c<0)g=-g;a/=g;b/=g;c/=g;let D=b*b-4n*a*c;if(D<0)return[];let sr=BigInt(Math.floor(Math.sqrt(Number(D))));if(sr*sr===D)return [...new Map([rational(-b-sr,2n*c),rational(-b+sr,2n*c)].map(z=>[z.key,z])).values()];
    return [-1,1].map(branch=>({a,b,c,branch,key:"root("+[a,b,c].join(",")+","+branch+")"}))}
  function signAt(co,x){const [a,b,c]=co.map(BigInt);if(x.q)return sgn(a*x.q*x.q+b*x.p*x.q+c*x.p*x.p);const k0=a*x.c-c*x.a,k1=b*x.c-c*x.b;return k1?sgn(k1)*cmp(x,rational(-k0,k1)):sgn(k0)}
  function nonneg(co,l,h){if(signAt(co,l)<0||signAt(co,h)<0)return false;const [a,b,c]=co;if(c<=0)return true;const x=rational(-b,2*c);return cmp(l,x)>=0||cmp(x,h)>=0||4*a*c-b*b>=0}
  const max=(a,b)=>cmp(a,b)<0?b:a, min=(a,b)=>cmp(a,b)<0?a:b;
  function feasible(y0,y1,z0,z1){let l=ZERO,h=ONE;for(const [v,s] of [[y0,y1-y0],[z0,z1-z0]]){if(s>0)l=max(l,rational(-v,s));else if(s<0)h=min(h,rational(-v,s));else if(v<0)return null}return cmp(l,h)<=0?[l,h]:null}
  function evalTables(p,q){const w=rows.map((u,i)=>support&(1<<i)?26*q-16*p:10*p),mass=new Int32Array(8192),energy=new Int32Array(8192);for(let mask=1;mask<8192;mask++){const bit=mask&-mask,i=31-Math.clz32(bit),rest=mask^bit;mass[mask]=mass[rest]+w[i];energy[mask]=energy[rest]+w[i]*mass[rest&rows[i]]}return {w,mass,energy,goal:65*q}}
  const evals=[[0,1],[1,2],[1,1]].map(([p,q])=>evalTables(p,q)),classes=new Map(),allCuts=new Map();let feasibleCount=0,all=0;
  for(let pivot=0;pivot<13;pivot++){const allowed=8191^(1<<pivot);for(let m=allowed;;m=(m-1)&allowed){all++;let y=evals.map(({mass,goal})=>goal-mass[m]);const I=feasible(y[0],y[2],evals[0].w[pivot]-y[0],evals[2].w[pivot]-y[2]);if(I){feasibleCount++;let [a,v,w]=evals.map(({mass,energy},i)=>energy[m]+y[i]*mass[m&rows[pivot]]);const b=v-w-3*a,c=w-a-b,co=[a,b,c],key=JSON.stringify([I[0].key,I[1].key,...co]);if(!classes.has(key))classes.set(key,{I,co,m,pivot});for(const x of I)allCuts.set(x.key,x)}if(!m)break}}
  if(all!==53248||feasibleCount!==24458)throw Error("coverage");
  const cuts=[...allCuts.values()].sort(cmp),cs=[...classes.values()],segments=[];let proposed=0,comparison=0,extra=0;
  const delta=(a,b)=>a.map((v,i)=>v-b[i]);
  function split(l,h,allowed,depth=0){if(depth>100)throw Error("envelope recursion limit");const x=middle(l,h);let best=allowed[0];for(const z of allowed){if(signAt(delta(z.co,best.co),x)<0)best=z}
    for(const z of allowed){++proposed;const diff=delta(z.co,best.co);if(nonneg(diff,l,h))continue;
      let cut=roots(diff).find(s=>(s.q?cmp(l,s)<0&&cmp(s,h)<0:compareRootToFraction(s,ZERO)>0&&compareRootToFraction(s,ONE)<0&&cmp(l,s)<0&&cmp(s,h)<0));
      if(!cut)throw Error("missing internal sign change "+[l.key,h.key,z.co,best.co]);++extra;split(l,cut,allowed,depth+1);split(cut,h,allowed,depth+1);return}
    segments.push({l,h,co:best.co,m:best.m,pivot:best.pivot})}
  for(let i=1;i<cuts.length;i++){let l=cuts[i-1],h=cuts[i];split(l,h,cs.filter(z=>cmp(z.I[0],l)<=0&&cmp(h,z.I[1])<=0))}
  let pieces=[],witnesses=[];for(const row of segments){for (const [target,witness] of [[pieces,false],[witnesses,true]]){const prev=target.at(-1);if(prev&&prev.co.join()===row.co.join()&&(!witness||prev.m===row.m&&prev.pivot===row.pivot))prev.h=row.h;else target.push({...row})}}
  for(const x of cs)for(const p of pieces){const l=max(x.I[0],p.l),h=min(x.I[1],p.h);if(cmp(l,h)<=0){comparison++;if(!nonneg(delta(x.co,p.co),l,h))throw Error("incorrect lower envelope");if(observe)observe(x.co,p.co,l,h,support)}}
  for(const p of witnesses){const a=cs.find(x=>x.m===p.m&&x.pivot===p.pivot&&x.co.join()===p.co.join()&&cmp(x.I[0],p.l)<=0&&cmp(p.h,x.I[1])<=0);if(!a)throw Error("uncertified witness")}
  for(let i=1;i<pieces.length;i++){const a=pieces[i-1],b=pieces[i];if(cmp(a.h,b.l)||signAt(delta(a.co,b.co),b.l)!==0)throw Error("discontinuous")}
  if(signAt(delta(pieces[0].co,[338,0,0]),ZERO)||signAt(delta(pieces.at(-1).co,[300,0,0]),ONE))throw Error("wrong endpoints");
  return {support,policies:all,feasible:feasibleCount,classes:cs.length,closed_comparisons:comparison,proposal_comparisons:proposed,extra_splits:extra,denominator:16900,pieces:pieces.map(z=>[z.l.key,z.h.key,z.co]),attaining:witnesses.map(z=>[z.l.key,z.h.key,z.co,z.m,z.pivot])}
}

export function cycleMasks() {
  const rows=[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392];
  const bitCount=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const cycles=[];
  for(let m=0;m<8192;m++){
    if(bitCount(m)!==5)continue;
    if(rows.every((r,i)=>!(m&(1<<i))||bitCount(m&r)===2))cycles.push(m);
  }
  return cycles;
}


if(process.argv[1] && resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
  const args=process.argv.slice(2).map(Number);
  const cycles=cycleMasks();
  if(cycles.length!==66)throw Error('incorrect induced-cycle census');
  const selected=args.length?args:cycles;
  if(!selected.every(m=>cycles.includes(m)))throw Error('input must be an induced five-cycle mask');
  const result=selected.map(support => orbitEnvelope(support));
  process.stdout.write(JSON.stringify(result,null,2)+'\n');
}
