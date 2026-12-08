import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const [mode,bankPath,parentPath,...rest]=process.argv.slice(2);
const bank=JSON.parse(readFileSync(bankPath,'utf8')), parent=readFileSync(parentPath,'utf8');
const sha=x=>createHash('sha256').update(x).digest('hex');
if(sha(JSON.stringify(bank))!=='c0c9d46f7067c8b40d3e3ebe2f0460f2c4234153ad4788e1c3ff0d96de2a4f58' || sha(parent)!=='fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544')throw Error('Incorrect immutable registered input');
const match=parent.slice(parent.lastIndexOf('def H2 : Prop :=')).match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s);
const masks=[...match[0].matchAll(/\((\d+),(\d+)\)/g)].map(z=>[+z[1],z[2]]);
if(masks.length!==25)throw Error('Registered mask count');
function independentWeights(bank,masks){
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  function lcm(a,b){return a/gcd(a,b)*b}
  function factor(n){const fs=[];for(let p=2;p<=n;p++)if(n%p===0){let power=1;while(n%p===0){n/=p;power*=p}fs.push([p,power])}return fs;}
  function inv(a,m){let x=0,y=1,u=m,v=a;while(v){const k=Math.floor(u/v);[u,v]=[v,u%v];[x,y]=[y,x-k*y]}return(x%m+m)%m};
  const C=278460;
  const rules=bank.map(([a,d,f],i)=>{const m=5*a*d,Q=m/gcd(C,m),fs=factor(Q),q=fs.filter(t=>t[0]<=5).reduce((v,[,h])=>v*h,1),foreign=fs.filter(t=>t[0]>5);
    const r=((-((f+1)/gcd(C,m))*inv((C/gcd(C,m))%Q,Q))%Q+Q)%Q;
    if((C*r+1+f)%m)throw Error('Original condition does not match');return {i,q,foreign,m,f,r};});
  const primes=[...new Set(rules.filter(z=>z.foreign.length===2).flatMap(z=>z.foreign.map(x=>x[0])))].sort((a,b)=>a-b);
  const gr=new Set(primes), graphRules=rules.filter(z=>z.foreign.some(x=>gr.has(x[0]))), mono=rules.filter(z=>z.foreign.length===1&&!gr.has(z.foreign[0][0]));
  const inside=rules.filter(z=>!z.foreign.length), base=rules.reduce((n,z)=>lcm(n,z.q),1), networkModulus=graphRules.reduce((n,z)=>lcm(n,z.q),1);
  const isoMod=mono.reduce((n,z)=>lcm(n,z.q),1), unit=new Map(masks.map(([p,b])=>[p,BigInt(b)]));
  const powers=new Map(masks.map(([p])=>[p,p]));for(const z of rules)for(const [p,pp] of z.foreign)powers.set(p,Math.max(pp,powers.get(p)||1));
  const factors=Array.from({length:isoMod},()=>[1n,1n]);const eligible=[BigInt(base),BigInt(base)];
  for(const [p,W] of powers){
    const local=mono.filter(z=>z.foreign[0][0]===p);
    const ys=[];let primeEligible=0;
    for(let y=0;y<W;y++){const b=(C*y+1)%p, mask=unit.get(p);if(mask!==undefined&&!(mask>>BigInt(b)&1n))continue;ys.push(y);if(b)primeEligible++;}
    eligible[0]*=BigInt(ys.length);eligible[1]*=BigInt(primeEligible);
    if(gr.has(p))continue;
    for(let j=0;j<isoMod;j++){let both=0,pu=0;for(const y of ys){let hits=false;for(const z of local){
      const w=z.foreign[0][1],u=j+z.q*((((y-j)*inv(z.q%w,w))%w+w)%w);
      if((C*u+1+z.f)%z.m===0){hits=true;break}}
      if(!hits){both++;if((C*y+1)%p)pu++;}
    }factors[j][0]*=BigInt(both);factors[j][1]*=BigInt(pu);}
  }
  const ids=new Map(),cache=new Map(),reps=[],weights=[];
  for(let k=0;k<base;k++)if(!inside.some(z=>(C*k+1+z.f)%z.m===0)){
    const j=k%networkModulus;
    if(!cache.has(j)){const sig=graphRules.filter(z=>j%z.q===z.r%z.q&&z.q>1).map(z=>z.i).join('/');
      if(!ids.has(sig)){ids.set(sig,ids.size);reps.push(j);weights.push([0n,0n])}cache.set(j,ids.get(sig));}
    const i=cache.get(j),v=factors[k%isoMod];weights[i][0]+=v[0];weights[i][1]+=v[1];
  }
  return{base,networkModulus,primes,reps,weights:weights.map(r=>r.map(String)),eligible:eligible.map(String)};
}

function forestCounter(bank,masks,coordinate,expectedPrimes){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  function factor(n){const v=[];for(let p=2;p*p<=n;p++){if(n%p)continue;let w=1;while(n%p===0){w*=p;n/=p}v.push([p,w])}if(n>1)v.push([n,n]);return v}
  function inverse(a,m){let u=a,v=m,x=1,y=0;while(v){const q=Math.floor(u/v);[u,v]=[v,u%v];[x,y]=[y,x-q*y]}return (x%m+m)%m}
  const rules=bank.map(([a,d,f])=>{const m=5*a*d,g=gcd(278460,m),q=m/g,r=((-(f+1)/g*inverse((278460/g)%q,q))%q+q)%q;
    const support=factor(q),base=support.filter(([p])=>p<=5).reduce((t,[,w])=>t*w,1),out=support.filter(([p])=>p>5);
    if((278460*r+1+f)%m)throw Error('Incorrect modular inverse');return{q,r,base,out};});
  const primes=[...new Set(rules.filter(z=>z.out.length===2).flatMap(z=>z.out.map(t=>t[0])))].sort((a,b)=>a-b);
  if(String(primes)!==String(expectedPrimes))throw Error('Prime graph disagreement');
  const active=rules.filter(z=>coordinate%z.base===z.r%z.base),binary=active.filter(z=>z.out.length===2);
  const maskMap=new Map(masks.map(([p,b])=>[p,BigInt(b)]));
  const nodes=primes.map(p=>{
    const W=rules.reduce((n,z)=>Math.max(n,z.out.find(k=>k[0]===p)?.[1]||1),p);
    const values=new Map();const uni=active.filter(z=>z.out.length===1&&z.out[0][0]===p);
    const marked=new Set(binary.filter(z=>z.out.some(t=>t[0]===p)).map(z=>z.r%p));
    for(let k=0;k<W;k++){
      const pv=(278460*k+1)%p,m=maskMap.get(p);
      if(m!==undefined && !(m>>BigInt(pv)&1n))continue;
      if(uni.some(z=>k%z.out[0][1]===z.r%z.out[0][1]))continue;
      const label=marked.has(k%p)?k%p:-1;
      if(!values.has(label))values.set(label,[0n,0n]);values.get(label)[0]++;if(pv)values.get(label)[1]++;
    }
    const labels=[...values.keys()].sort((a,b)=>a-b);
    return {p,labels,weight:labels.map(x=>values.get(x)),index:new Map(labels.map((r,i)=>[r,i])),adj:new Map()};
  });
  if(nodes.some(n=>!n.labels.length))return {counts:['0','0'],cut:[],assignments:0};
  const id=new Map(primes.map((q,i)=>[q,i]));
  for(const z of binary){
    const [a,b]=z.out.map(g=>id.get(g[0])), x=nodes[a].index.get(z.r%primes[a]),y=nodes[b].index.get(z.r%primes[b]);
    if(x===undefined||y===undefined)continue;
    for(const [v,u,i,j] of [[a,b,x,y],[b,a,y,x]]){
      const row=nodes[v].adj;if(!row.has(u))row.set(u,new Int32Array(nodes[v].labels.length));
      row.get(u)[i]|=1<<j;
    }
  }
  // Initially remove leaves. Every remaining cycle can be broken by conditioning on a vertex.
  const G=new Map(nodes.map((n,i)=>[i,new Set(n.adj.keys())]));
  const cut=[];function remove(x){for(const y of G.get(x))G.get(y).delete(x);G.delete(x)}
  while(G.size){
    const leaf=[...G.keys()].find(x=>G.get(x).size<2);if(leaf!==undefined){remove(leaf);continue}
    let x=-1,score=-1;for(const [v,E] of G){const s=E.size*E.size/nodes[v].labels.length;if(s>score){score=s;x=v}}
    cut.push(x);remove(x);
  }
  const cutset=new Set(cut),roots=[],parent=new Map(),children=nodes.map(()=>[]),touch=nodes.map(()=>new Set());
  const seen=new Set(cut),desc=nodes.map((_,i)=>[i]);
  function orient(v,prev){seen.add(v);parent.set(v,prev);
    for(const u of nodes[v].adj.keys()){if(cutset.has(u)){touch[v].add(u);continue}if(u===prev)continue;if(seen.has(u))throw Error('Feedback set left a cycle');
      children[v].push(u);orient(u,v);desc[v].push(...desc[u]);for(const t of touch[u])touch[v].add(t);}
  }
  for(let i=0;i<nodes.length;i++)if(!seen.has(i)){roots.push(i);orient(i,-1)}
  const reductions=nodes.map((_,v)=>[...touch[v]].map(x=>{
    const domain=nodes[x],adjacent=desc[v].filter(i=>domain.adj.has(i)), seen=new Map();
    const values=domain.labels.map((_,i)=>{const id=adjacent.map(u=>domain.adj.get(u)[i]).join(',');if(!seen.has(id))seen.set(id,seen.size);return seen.get(id)});
    return {x,radix:seen.size,values};
  }));
  const assignment=new Int32Array(nodes.length).fill(-1),memo=nodes.map(()=>new Map());
  function message(v){
    let key=0;for(const {x,radix,values} of reductions[v])key=key*radix+values[assignment[x]];
    if(memo[v].has(key))return memo[v].get(key);
    const n=nodes[v],child=children[v].map(message),weight=n.weight.map(([w,z],i)=>{
      for(const [x,forbid] of n.adj)if(cutset.has(x)&&(forbid[i]&(1<<assignment[x])))return [0n,0n];
      for(const data of child){w*=data[i][0];z*=data[i][1]}
      return [w,z];
    });
    let total=weight.reduce(([a,b],[u,v])=>[a+u,b+v],[0n,0n]),out;
    if(parent.get(v)===-1)out=total;
    else{const par=nodes[parent.get(v)],row=par.adj.get(v);out=par.labels.map((_,i)=>{let[a,b]=total;
      for(let k=row[i];k;k&=k-1){const j=31-Math.clz32(k&-k);a-=weight[j][0];b-=weight[j][1]}return[a,b]})}
    memo[v].set(key,out);return out;
  }
  let assignments=0;const ans=[0n,0n];
  function enumerate(h,w,z){
    if(h===cut.length){assignments++;for(const v of roots){const [l,k]=message(v);w*=l;z*=k}ans[0]+=w;ans[1]+=z;return}
    const v=cut[h],n=nodes[v];for(let i=0;i<n.labels.length;i++){
      let good=true;for(const [u,b] of n.adj)if(assignment[u]>=0 && (b[i]&(1<<assignment[u]))){good=false;break}
      if(!good)continue;assignment[v]=i;enumerate(h+1,w*n.weight[i][0],z*n.weight[i][1]);assignment[v]=-1;
    }
  }
  enumerate(0,1n,1n);return {counts:ans.map(String),cut:cut.map(v=>primes[v]),assignments,forestMessages:memo.reduce((n,m)=>n+m.size,0)};
}
const data=independentWeights(bank,masks);
if(mode==='range'){
  const [first,last]=rest.map(Number),rows=[];
  if(!(0<=first&&first<last&&last<=data.reps.length))throw Error('Invalid group interval');
  for(let i=first;i<last;i++){const res=forestCounter(bank,masks,data.reps[i],data.primes);rows.push({group:i,representative:data.reps[i],...res});}
  console.log(JSON.stringify({first,last,rows},null,2));
} else if(mode==='aggregate'){
  const all=rest.flatMap(file=>JSON.parse(readFileSync(file,'utf8')).rows).sort((a,b)=>a.group-b.group),totals=[0n,0n];
  if(all.length!==data.reps.length)throw Error('Incomplete independently evaluated graph groups');
  for(let i=0;i<all.length;i++){const row=all[i];if(row.group!==i||row.representative!==data.reps[i])throw Error('Case mismatch');
    for(let q=0;q<2;q++)totals[q]+=BigInt(row.counts[q])*BigInt(data.weights[i][q]);}
  console.log(JSON.stringify({groups:all.length,allMasked:{uncovered:String(totals[0]),denominator:data.eligible[0]},primeCompatibleMasked:{uncovered:String(totals[1]),denominator:data.eligible[1]}},null,2));
} else throw Error('Expected range or aggregate');
