import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function verifyTangent(rows,registry) {
  const V=rows.map((_,i)=>i),K=[0,1,2,3,4],has=(m,i)=>Boolean(m&(1<<i)), members=(m,A=V)=>A.filter(i=>has(m,i));
  const need=(v,n)=>{if(!v)throw Error(n)};
  const cycle=(i,j)=>Math.abs(i-j)===1||Math.abs(i-j)===4;
  const validCycles=m=>members(m).length===5&&members(m).every(i=>members(m).filter(j=>has(rows[i],j)).length===2);
  const allCycles=Array.from({length:8192},(_,i)=>i).filter(validCycles);
  const es=V.flatMap(i=>V.filter(j=>i<j&&has(rows[i],j)).map(j=>[i,j]));
  need(es.length===28&&allCycles.length===66,'source physical graph');
  const families=[];
  for(let f=0;f<32;f++)if(members(f,K).length===2)for(const p of K)if(!has(f,p)){
    const x=K.map(i=>i===p?1:has(f,i)?2:0),d=K.map(i=>x[(i+1)%5]+x[(i+4)%5]);
    const e=K.reduce((s,i)=>s+x[i]*x[(i+1)%5],0);
    if(e===2){need(d[p]===2,'pivot marginal');families.push({f,p,x,d})}
  }
  need(families.length===10&&K.every(i=>families.reduce((s,q)=>s+(has(q.f,i)?q.d[i]-2:0),0)===-6),'inside coefficient');
  const coefficientTables=[];
  for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)if(!cycle(a,b)){
    const included=families.filter(q=>q.x[a]+q.x[b]<=2);
    const sa=included.reduce((s,q)=>s+q.x[a],0),sb=included.reduce((s,q)=>s+q.x[b],0);
    need(included.length===6&&sa===3&&sb===3,'padded twin coefficients');
    coefficientTables.push({slotPair:[a,b],included:included.length,first:sa,second:sb});
  }
  const lowProfiles={};
  function profile(support,cycles){
    const hist={},mvs=members(support);let minimum=100;
    for(const m of cycles.filter(c=>(c&support)===c)){
      const counts=[0,0,0];
      for(const i of mvs.filter(i=>!has(m,i))){const n=members(m).filter(j=>has(rows[i],j)).length;need(n<=2,'triangle in cycle neighborhood');counts[n]++}
      hist[counts]=(hist[counts]||0)+1;minimum=Math.min(minimum,2*counts[0]+counts[1]);
    }
    return {cycles:Object.values(hist).reduce((a,b)=>a+b,0),missingCycleIncidenceMinimum:minimum,histogram:hist};
  }
  for(const mask of [8191,2037,2041])lowProfiles[mask]=profile(mask,allCycles);

  // Exact rationals for an independent construction on the original vertices.
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  function rat(n,d=1n){if(typeof n!=='bigint')n=BigInt(n);if(typeof d!=='bigint')d=BigInt(d);
    need(d>0n,'positive denominator');let g=gcd(n>=0n?n:-n,d);return [n/g,d/g]}
  const zero=rat(0),one=rat(1),half=rat(1,2),cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0;
  const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b));
  const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>{need(b[0]>0n,'division');return rat(a[0]*b[1],a[1]*b[0])};
  const sum=a=>a.reduce(add,zero),sumMask=(a,m)=>sum(members(m).map(i=>a[i])),abs=a=>a[0]<0n?neg(a):a;
  const l1=(x,y)=>sum(x.map((a,i)=>abs(sub(a,y[i])))),mix=(x,y,t)=>x.map((v,i)=>add(v,mul(t,sub(y[i],v))));
  const undirected=x=>sum(es.map(([i,j])=>mul(x[i],x[j])));
  const form=(x,y)=>sum(es.map(([i,j])=>add(mul(x[i],y[j]),mul(x[j],y[i]))));
  const neighbor=(x,i)=>sum(V.filter(j=>has(rows[i],j)).map(j=>x[j]));
  let traversals=0,instances=0,rawHalves=0,sourceChecks=0,seenGains=0;
  const registryMasks=new Set(registry.cert.map(x=>x.support));
  for(const row of registry.cert){
    const cl=row.classes,ct=V.map(i=>cl.findIndex(m=>has(m,i))),supp=row.support;
    need(cl.length===5 && cl.every(m=>m) && cl.reduce((x,m)=>x|m,0)===supp,'registered classes');
    for(const i of members(supp))for(const j of members(supp))need(has(rows[i],j)===cycle(ct[i],ct[j]),'original induced blowup relation');
    const trans=[];
    function walk(k,m){if(k===5){trans.push(m);return}for(const i of members(cl[k]))walk(k+1,m|(1<<i))}
    walk(0,0);need(trans.every(m=>validCycles(m))&&trans.length===row.contained_cycles.length&&row.contained_cycles.every(m=>trans.includes(m)),'source cyclic transversals');
    traversals+=trans.length;sourceChecks++;
    for(const mode of [0,1]){
      const weights=V.map(i=>mode?1+((7*i+3)%11):1), classDen=cl.map(m=>members(m).reduce((s,i)=>s+weights[i],0));
      const c=V.map(i=>ct[i]===-1?zero:rat(weights[i],5*classDen[ct[i]])), tRaw=V.map(i=>mode?1+((11*i+row.support)%17):1),tot=tRaw.reduce((x,y)=>x+y,0),y=tRaw.map(x=>rat(x,tot));
      const w=mix(c,y,rat(1,4096)),D=l1(w,c);
      need(cmp(sum(c),one)===0 && cmp(sum(w),one)===0 && cmp(D,rat(1,5))<=0,'probability weight');
      const slots=V.map(i=>{
        if(ct[i]>=0)return [];
        const seen=K.filter(k=>members(cl[k]).some(j=>has(rows[i],j)));
        need(seen.length<=2 && (seen.length<2||!cycle(seen[0],seen[1])),'actual support of an outsider');
        for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)if(!cycle(a,b)&&seen.every(i=>i===a||i===b))return [a,b];
        throw Error('missing padded pair');
      });
      const linear=[],remainders=[],costs=[];
      for(const q of families){
        const full=V.filter(i=>ct[i]>=0?has(q.f,ct[i]):q.x[slots[i][0]]+q.x[slots[i][1]]<=2);
        const max=sumMask(w,cl[q.p]),res=sub(half,sum(full.map(i=>w[i]))),fraction=div(res,max);
        const x=V.map(i=>ct[i]===q.p?mul(half,c[i]):full.includes(i)?c[i]:zero);
        const z=V.map(i=>ct[i]===q.p?mul(fraction,w[i]):full.includes(i)?w[i]:zero);
        need(cmp(sum(x),half)===0&&cmp(sum(z),half)===0&&V.every(i=>cmp(z[i],zero)>=0&&cmp(z[i],w[i])<=0),'original selector');
        need(cmp(undirected(x),rat(1,50))===0&&cmp(l1(z,x),D)<=0,'balanced selector and L1 contraction');
        const diff=z.map((a,i)=>sub(a,x[i])),L=form(x,diff),R=undirected(diff),cost=undirected(z);
        need(cmp(cost,add(rat(1,50),add(L,R)))===0 && cmp(R,mul(rat(1,8),mul(D,D)))<=0,'original quadratic expansion and signed Mantel');
        linear.push(L);remainders.push(R);costs.push(cost);rawHalves++;
      }
      const A=mul(rat(3,20),sub(rat(2,5),form(c,w))), mean=div(sum(linear),rat(10)), upper=add(sub(rat(1,50),A),mul(rat(1,8),mul(D,D)));
      need(cmp(mean,neg(A))===0,'exact averaged ordered first variation');
      const best=costs.reduce((a,b)=>cmp(a,b)<0?a:b);
      need(cmp(best,upper)<=0 && cmp(upper,rat(1,50))<0,'strict original ray near the entire product');
      const expected=sum(trans.map(m=>{
        const probability=members(m).reduce((t,i)=>mul(t,mul(rat(5),c[i])),one);
        const miss=sum(V.map(i=>mul(w[i],rat(2-members(m).filter(j=>has(rows[i],j)).length))));
        return mul(probability,miss);
      }));
      need(cmp(A,mul(rat(3,100),expected))===0,'weighted transversal expression');
      if(cmp(best,upper)<0)seenGains++;instances++;
    }
  }
  need(registryMasks.size===324&&registry.maximal.length===42&&traversals===830,'original support registry');
  return {graphEdges:es.length,physicalPentagons:allCycles.length,registeredBalancedSupports:sourceChecks,maximalProducts:registry.maximal.length,
    weightedTransversalCombinations:traversals,originalCyclePhysicalSelectors:families.length,coefficientTables,
    supportCensuses:lowProfiles,rationalBlowupPerturbations:instances,independentPhysicalHalves:rawHalves,
    strictSampleConclusions:seenGains};
}
const get=n=>readFileSync(new URL(n,import.meta.url),'utf8'),sha=t=>createHash('sha256').update(t).digest('hex');
const guard=get('../../../c00-sharpness/C00PrimitiveGuard.lean'),blob=get('../three-pentagon-halves/cyclic-fibres.json');
if(sha(guard)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'||sha(blob)!=='5614a658303066b712cbd7391fa018cc8da286fca1bc1183c08b12a07b2af4d9')throw Error('original source authentication');
const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{if(+m[1]!==i)throw Error('row');return +m[2]});
console.log(JSON.stringify({originalGraphSHA256:sha(guard),originalFibresSHA256:sha(blob),...verifyTangent(rows,JSON.parse(blob))},null,2));