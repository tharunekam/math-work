import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function independentF3(rows,certificate,cyclic) {
  const need=(yes,text)=>{if(!yes)throw Error(text)};
  const V=Array.from({length:13},(_,i)=>i), U=V.slice(0,8), mod=i=>(i%8+8)%8;
  const flag=(m,i)=>(m>>i)&1, mask=S=>S.reduce((m,i)=>m|(1<<i),0);
  const count=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const edges=V.flatMap(i=>V.filter(j=>i<j&&flag(rows[i],j)).map(j=>[i,j]));
  const f3=U.map(i=>mask(U.filter(j=>[3,4,5].includes(mod(j-i)))));
  const c5=U.slice(0,5).map(i=>mask(U.slice(0,5).filter(j=>(j-i+5)%5===1||(j-i+5)%5===4)));
  const field=(a,i)=>a[mod(i)];
  const block=(a,i)=>field(a,i)+field(a,i+1)+field(a,i+2)+field(a,i+3);
  const score=(a,i,side)=>field(a,i+(side==='L'?0:3))+2*(field(a,i+1)+field(a,i+2));
  const reps=[[0,1,2,3],[0,2,3,5]];
  const choices=[[[0,'L',6],[1,'L',3],[2,'L',2],[2,'R',5]],
    [[0,'L',3],[2,'R',2],[3,'L',2],[5,'R',3]]];
  const transversals=new Map();
  const coefficients=[];
  for(let type=0;type<2;type++) for(const k of U) {
    const high=mask(reps[type].map(j=>mod(j+k)));
    need(!transversals.has(high)&&[0,1,2,3].every(i=>flag(high,i)!==flag(high,i+4)),'transversal orbit');
    const candidates=choices[type].map(([i,side,n])=>[mod(i+k),side,n]);
    const expansion=[];
    for(const v of U){
      const a=U.map(j=>+(j===v));
      const lhs=candidates.reduce((sum,[i,lr,n])=>sum+n*score(a,i,lr),0);
      const rhs=type===0?6*block(a,k)+9*block(a,k+1)+5*block(a,k+2):6+2*field(a,k+4);
      need(lhs===rhs,'original linear identity');expansion.push(lhs);
    }
    need(candidates.every(([i])=>flag(high,i)),'selector is not in a high block');
    transversals.set(high,{type,shift:k,choices:candidates});coefficients.push({high,type,shift:k,coefficients:expansion});
  }
  const targetMasks=Array.from({length:256},(_,m)=>m).filter(m=>[0,1,2,3].every(i=>flag(m,i)!==flag(m,i+4)));
  need(targetMasks.length===16&&targetMasks.every(m=>transversals.has(m)),'complete literal high-block transversal table');
  let swapped=0;
  for(const k of U)for(const i of U)for(const v of U)for(const side of ['L','R']){
    const a=U.map(j=>+(j===v)), reflected=U.map(j=>field(a,k-j));
    need(score(reflected,i,side)===score(a,k-i-3,side==='L'?'R':'L'),'vertex reflection block convention');
    swapped++;
  }
  const deletion=[0,2,2,4,-1,1,3,3], targetEdges=U.flatMap(i=>U.filter(j=>i<j&&flag(f3[i],j)).map(j=>[i,j]));
  let deletionEdges=0;
  for(const missing of U) {
    const k=missing-4, color=U.map(j=>deletion[mod(j-k)]);
    for(const [i,j] of targetEdges)if(i!==missing&&j!==missing){
      need(flag(c5[color[i]],color[j]),'F3 puncture does not map to C5');deletionEdges++;
    }
  }

  // Independent constraint propagation on each original support.
  function hom(s,target) {
    if(!s)return true;
    const full=(1<<target.length)-1, first=V.find(i=>flag(s,i));
    const domains=V.map(i=>flag(s,i)?full:0);
    domains[first]=1; // both circular targets are vertex-transitive
    function extend(left,d) {
      if(!left)return true;
      let v=-1,best=20,degree=-1;
      for(const j of V)if(flag(left,j)){
        const n=count(d[j]), deg=count(rows[j]&left);
        if(n<best||(n===best&&deg>degree)){v=j;best=n;degree=deg}
      }
      if(!best)return false;
      const rest=left^(1<<v);
      for(let options=d[v];options;options&=options-1){
        const c=31-Math.clz32(options&-options), next=d.slice();
        let valid=true;
        for(const j of V)if(flag(rest&rows[v],j)){
          next[j]&=target[c];
          if(!next[j]){valid=false;break}
        }
        if(valid&&extend(rest,next))return true;
      }
      return false;
    }
    return extend(s,domains);
  }
  function validateMaps(registry,target){
    let ordered=0;
    for(const {support,labels} of registry){
      need(labels.length===13 && V.every(i=>flag(support,i)?Number.isInteger(labels[i])&&labels[i]>=0&&labels[i]<target.length:labels[i]===-1),'physical class labels');
      for(const [i,j] of edges)if(flag(support,i)&&flag(support,j)){
        need(flag(target[labels[i]],labels[j])&&flag(target[labels[j]],labels[i]),'original graph edge');ordered+=2;
      }
    }
    return ordered;
  }
  const f3Edges=validateMaps(certificate.maximal,f3), c5Edges=validateMaps(cyclic.maximal,c5);
  const yes=new Set(), cYes=new Set(), newBySize={}, onlySizePairs={};
  let forcedSurjections=0;const mappedPairs=[];
  for(let s=0;s<8192;s++){
    const positive=hom(s,f3),positive5=hom(s,c5);
    const mx=certificate.maximal.filter(x=>(x.support&s)===s), cm=cyclic.maximal.some(x=>(x.support&s)===s);
    need(positive===(mx.length>0)&&positive5===cm&&(!positive5||positive),'independent graph-homomorphism classification');
    if(positive)yes.add(s);
    if(positive5)cYes.add(s);
    if(positive&&!positive5){
      newBySize[count(s)]=(newBySize[count(s)]||0)+1;
      for(const x of mx){
        const image=mask(V.filter(i=>flag(s,i)).map(i=>x.labels[i]));
        need(image===255,'new original support fails to meet all eight fibers');
        forcedSurjections++;mappedPairs.push([s,x]);
        const pair=count(s)+'/'+count(x.support);
        onlySizePairs[pair]=(onlySizePairs[pair]||0)+1;
      }
    }
  }
  const maximal=[...yes].filter(s=>V.every(i=>flag(s,i)||!yes.has(s|(1<<i))));
  need(maximal.length===27 && certificate.maximal.every(x=>maximal.includes(x.support)) && yes.size===8072 && cYes.size===7638,'original 27 maximal supports');

  // Exact physical selectors on every nonnegative integer profile of total at most 12.
  function selector(a,account=true) {
    const M=a.reduce((x,y)=>x+y,0), delta=Math.min(...a), x=U.map(()=>0);
    const tri=U.find(i=>2*(field(a,i)+field(a,i+1)+field(a,i+2))>=M);
    let key;
    if(tri!==undefined){
      let left=M;
      for(const v of [tri,mod(tri+1),mod(tri+2)]){
        x[v]=Math.min(left,2*a[v]);left-=x[v];
      }
      need(left===0,'zero-cost triple mass');key='triple';
    } else {
      let high=0;
      for(let i=0;i<4;i++)high|=1<<(2*block(a,i)>=M?i:i+4);
      const t=transversals.get(high), pick=t.choices.reduce((best,c)=>score(a,c[0],c[1])>score(a,best[0],best[1])?c:best);
      const [i,side]=pick, mark=score(a,i,side);
      need(5*mark>=3*M+delta && mark<=M,'certified score threshold');
      const outer=side==='L'?i:mod(i+3),pivot=side==='L'?mod(i+3):i;
      for(const j of [outer,mod(i+1),mod(i+2)])x[j]=2*a[j];
      x[pivot]=M-x.reduce((a,b)=>a+b,0);
      const u=targetEdges.reduce((v,[i,j])=>v+x[i]*x[j],0);
      need(u===2*a[outer]*x[pivot] && (M-mark)**2-2*u===(a[outer]-x[pivot])**2,'exact AM-GM slack');
      key=t.type+'/'+side;if(account)seenHigh.add(high);
    }
    const e=targetEdges.reduce((v,[i,j])=>v+x[i]*x[j],0);
    need(x.reduce((s,q)=>s+q,0)===M && U.every(i=>0<=x[i]&&x[i]<=2*a[i]),'half feasibility');
    need(50*e<=(2*M-delta)**2,'quantitative original F3 bound');
    if(key==='triple')need(e===0,'triple adjacency');
    if(account)branch[key]=(branch[key]||0)+1;
    return {M,x,e,key};
  }
  const branch={},seenHigh=new Set();let profiles=0;
  const weights=U.map(()=>0);
  function compositions(k,remaining) {
    if(k===7){weights[k]=remaining;selector(weights);profiles++;return}
    for(let n=0;n<=remaining;n++){weights[k]=n;compositions(k+1,remaining-n)}
  }
  for(let total=1;total<=12;total++)compositions(0,total);
  need(profiles===125969,'exact profile sweep');
  const example=[49,17,16,16,24,27,10,11];
  const rightA=selector(example,false);
  need(rightA.key==='0/R','an actual right-side witness for consecutive high blocks');
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let physicalLifts=0,strictMissing=0;
  for(const [support,map] of mappedPairs)for(const example of [0,1]){
    const w=V.map(i=>flag(support,i)?(example?1+(7*i)%13:1):0), a=U.map(()=>0);
    for(const i of V)if(w[i])a[map.labels[i]]+=w[i];
    const {M,x,e}=selector(a,false),delta=Math.min(...a);
    need(delta>0,'full image positive original test');
    const D=a.reduce((v,z)=>v*BigInt(z)/gcd(v,BigInt(z)),1n);
    const s=V.map(i=>w[i]?D*BigInt(x[map.labels[i]]*w[i])/BigInt(a[map.labels[i]]):0n);
    need(s.reduce((v,y)=>v+y,0n)===D*BigInt(M)&&V.every(i=>s[i]>=0n&&s[i]<=2n*D*BigInt(w[i])),'original normalized lift');
    const u=edges.reduce((v,[i,j])=>v+s[i]*s[j],0n);
    need(u<=D*D*BigInt(e) && 50n*u<=D*D*BigInt((2*M-delta)**2) && (2*M-delta)**2<4*M*M,'genuine strict original edge energy');
    if(u<D*D*BigInt(e))strictMissing++;
    physicalLifts++;
  }
  return {extraConsecutiveRightFixture:{weights:example,doubledSelector:rightA.x},physicalOriginalLifts:physicalLifts,strictOriginalVsQuotient:strictMissing,mappedOriginalSupports:yes.size,C5MappedSupports:cYes.size,newStrictSupports:yes.size-cYes.size,
    independentTargetHomomorphismDecisions:2*8192,maximalF3Maps:maximal.length,maximalC5Maps:cyclic.maximal.length,
    originalDirectedEdgeChecks:{F3:f3Edges,C5:c5Edges},newStrictByOriginalSize:newBySize,
    mappingsThatMustHitEveryClass:forcedSurjections,newSupportMaximalMapIncidences:onlySizePairs,
    rotatedF3DeletionToC5EdgeChecks:deletionEdges,reflectionChecks:swapped,
    symbolicBasisCoefficientChecks:8*16,transversals:coefficients,policies:[...transversals.entries()].map(([mask,t])=>({mask,...t})),
    physicalSelectorProfiles:profiles,profileBranches:branch,profileTransversalMasks:[...seenHigh].sort((a,b)=>a-b)};
}

const get=path=>readFileSync(new URL(path,import.meta.url),'utf8');
const sha=txt=>createHash('sha256').update(txt).digest('hex');
const guard=get('../../../c00-sharpness/C00PrimitiveGuard.lean'),a=get('andrasfai-supports.json'),c=get('cyclic-homomorphisms.json');
if(sha(a)!=='bb1f731696054d8f2d23ef61f07866f7439e2485b228051b88be70610eb47b8d' || sha(c)!=='223b21d6b196ab5db5c8e39b6c9f0d6e5a364650544e13b919e124f745018d85')throw Error('original support map registries');
if(sha(guard)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('original guard');
const R=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map((r,i)=>{if(+r[1]!==i)throw Error('row mask');return +r[2]});
console.log(JSON.stringify({originalGuardSHA256:sha(guard),F3MapsSHA256:sha(a),C5MapsSHA256:sha(c),
  ...independentF3(R,JSON.parse(a),JSON.parse(c))},null,2));
