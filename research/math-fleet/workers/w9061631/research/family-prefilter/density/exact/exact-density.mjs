import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const [mode,bankPath,parentPath,...rest]=process.argv.slice(2);
const bank=JSON.parse(readFileSync(bankPath,'utf8')), parent=readFileSync(parentPath,'utf8');
const sha=x=>createHash('sha256').update(x).digest('hex');
if(sha(JSON.stringify(bank))!=='c0c9d46f7067c8b40d3e3ebe2f0460f2c4234153ad4788e1c3ff0d96de2a4f58' || sha(parent)!=='fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544')throw Error('Incorrect immutable registered input');
const match=parent.slice(parent.lastIndexOf('def H2 : Prop :=')).match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s);
const masks=[...match[0].matchAll(/\((\d+),(\d+)\)/g)].map(z=>[+z[1],z[2]]);
if(masks.length!==25)throw Error('Registered mask count');
function prepareDensity(bank,masks){
  const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
  function factors(n){const r=[];for(let p=2;p<=n;p++){if(n%p)continue;let w=1;while(n%p===0){n/=p;w*=p}r.push([p,w])}return r}
  const R=bank.map(([a,d,f],idx)=>{const m=5*a*d,q=m/gcd(m,278460);let residue=0;while(residue<q&&(278460*residue+1+f)%m)residue++;if(residue===q)throw Error('Unattainable source family');const parts=factors(q);return{idx,m,q,residue,base:parts.filter(([p])=>p<=5).reduce((t,[,w])=>t*w,1),out:parts.filter(([p])=>p>5)}});
  const M=R.reduce((t,z)=>lcm(t,z.base),1),maxPower=new Map(masks.map(([p])=>[p,p])),graph=new Set();
  for(const z of R){if(z.out.length>2)throw Error('Higher-order interaction');for(const [p,w] of z.out){maxPower.set(p,Math.max(w,maxPower.get(p)||1));if(z.out.length===2){if(p!==w)throw Error('Unexpected prime-power interaction');graph.add(p)}}}
  const primes=[...graph].sort((a,b)=>a-b), maskMap=new Map(masks.map(([p,m])=>[p,BigInt(m)]));
  const live=new Uint8Array(M).fill(1);for(const z of R.filter(z=>!z.out.length))for(let s=z.residue%z.base;s<M;s+=z.base)live[s]=0;
  const nr=R.filter(z=>z.out.length>=1&&graph.has(z.out[0][0])),D=nr.reduce((n,z)=>lcm(n,z.base),1);
  const labels=new Int32Array(D).fill(-1),keys=new Map,representatives=[];
  for(let k=0;k<M;k++){if(!live[k])continue;const j=k%D;if(labels[j]>=0)continue;const sig=nr.filter(z=>j%z.base===z.residue%z.base).map(z=>z.idx).join(',');
    if(!keys.has(sig)){keys.set(sig,keys.size);representatives.push(j)}labels[j]=keys.get(sig);}
  const denominator=[BigInt(M),BigInt(M)],tables=[];
  for(const [p,W] of maxPower){
    const mask=maskMap.get(p),values=[];const local=[0,0];
    for(let x=0;x<W;x++){const b=(278460*x+1)%p;if(mask!==undefined&&(mask>>BigInt(b)&1n)===0n)continue;values.push([x,b!==0]);local[0]++;if(b!==0)local[1]++}
    denominator[0]*=BigInt(local[0]);denominator[1]*=BigInt(local[1]);
    if(graph.has(p))continue;
    const rows=R.filter(z=>z.out.length===1&&z.out[0][0]===p),d=rows.reduce((n,z)=>lcm(n,z.base),1),counts=[];
    for(let j=0;j<d;j++){const act=rows.filter(z=>j%z.base===z.residue%z.base);let n=0,nu=0;for(const [x,unit] of values)if(!act.some(z=>x%z.out[0][1]===z.residue%z.out[0][1])){n++;if(unit)nu++}counts.push([BigInt(n),BigInt(nu)])}
    tables.push({d,counts});
  }
  const grouped=representatives.map(()=>[0n,0n]),mults=new Map;
  const cacheMod=tables.reduce((n,z)=>lcm(n,z.d),1);
  for(let k=0;k<M;k++)if(live[k]){
    const j=k%cacheMod;
    let w=mults.get(j);if(!w){w=[1n,1n];for(const {d,counts} of tables){const t=counts[j%d];w[0]*=t[0];w[1]*=t[1]}mults.set(j,w)}
    const g=grouped[labels[k%D]];g[0]+=w[0];g[1]+=w[1];
  }
  return {R,primes,representatives,record:{base:M,networkBase:D,groups:representatives.length,
    liveBase:live.reduce((a,b)=>a+b,0),isolatedCacheModulus:cacheMod,totalExternalPrimes:maxPower.size,
    networkPrimes:primes.length,denominators:denominator.map(String),weight:grouped.map(r=>r.map(String))}};
}

function networkCounter(R, masks, primes, j, primeOnly=false, limit=2000000) {
  const mk=new Map(masks.map(([p,n])=>[p,BigInt(n)]));
  const active=R.filter(z=>z.out.length && j%z.base===z.residue%z.base);
  const bin=active.filter(z=>z.out.length===2), unary=active.filter(z=>z.out.length===1);
  const nodes=[],pos=new Map();
  for(const p of primes){
    const exp=R.reduce((s,z)=>Math.max(s,z.out.find(([q])=>q===p)?.[1]||1),p),allowed=new Int32Array(p);
    const ur=unary.filter(z=>z.out[0][0]===p),pMask=mk.get(p);
    for(let v=0;v<exp;v++){
      const pv=(278460*v+1)%p;
      if(primeOnly && pv===0 || pMask!==undefined && (pMask>>BigInt(pv)&1n)===0n)continue;
      if(!ur.some(z=>v%z.out[0][1]===z.residue%z.out[0][1]))allowed[v%p]++;
    }
    const vals=[...new Set(bin.filter(z=>z.out.some(([q])=>q===p)).map(z=>z.residue%p))].filter(r=>allowed[r]).sort((a,b)=>a-b),weights=vals.map(r=>allowed[r]);
    const leftover=allowed.reduce((a,b)=>a+b,0)-weights.reduce((a,b)=>a+b,0);
    if(leftover)weights.push(leftover);
    const k=nodes.length;pos.set(p,k);nodes.push({p,values:vals,weights,index:new Map(vals.map((r,i)=>[r,i])),initial:(1<<weights.length)-1});
  }
  const pairs=new Map();for(const z of bin){const [[p],[q]]=z.out;const a=pos.get(p),b=pos.get(q),ra=nodes[a].index.get(z.residue%p),rb=nodes[b].index.get(z.residue%q);if(ra===undefined||rb===undefined)continue;
    const key=a+','+b;if(!pairs.has(key))pairs.set(key,{a,b,rs:[]});pairs.get(key).rs.push([1<<ra,1<<rb]);}
  const links=[...pairs.values()];let calls=0,memoHits=0,breaks=0,terms=0;const memo=new Map();
  const sums=nodes.map(n=>{const m=new Map();return mask=>{if(m.has(mask))return m.get(mask);let sum=0;for(let b=mask;b;b&=b-1)sum+=n.weights[31-Math.clz32(b&-b)];m.set(mask,sum);return sum}});
  function calc(vs,ms,es){
    if(++calls>limit)throw Error('Budget '+calls);
    if(vs.some(i=>!ms[i]))return 0n;
    const importEdges=[],degs=new Map(),cut=new Map(),adj=new Map();function touch(a,b,v){degs.set(a,(degs.get(a)||0)+1);cut.set(a,(cut.get(a)||0)|v);if(!adj.has(a))adj.set(a,[]);adj.get(a).push(b);}
    for(const id of es){const e=links[id];let x=0,y=0;for(const [l,r] of e.rs)if(ms[e.a]&l&&ms[e.b]&r){x|=l;y|=r}if(x){importEdges.push(id);touch(e.a,e.b,x);touch(e.b,e.a,y)}}
    let outside=1n,net=[];for(const i of vs)if(degs.has(i))net.push(i);else outside*=BigInt(sums[i](ms[i]));
    if(!net.length)return outside;
    const key=net.map(i=>i+'.'+ms[i]).join(',');if(memo.has(key)){memoHits++;return outside*memo.get(key)}
    const conn=new Set([net[0]]),stack=[net[0]];
    for(let k=0;k<stack.length;k++)for(const v of adj.get(stack[k]))if(!conn.has(v)){conn.add(v);stack.push(v)}
    let total=0n;
    if(conn.size<net.length){breaks++;const left=net.filter(i=>conn.has(i)),right=net.filter(i=>!conn.has(i));
      total=calc(left,ms,importEdges.filter(id=>conn.has(links[id].a)))*calc(right,ms,importEdges.filter(id=>!conn.has(links[id].a)));
    }else{
      let chosen=-1,best=-1;for(const i of net){const d=degs.get(i),mask=cut.get(i);let n=+(!!(ms[i]&~mask));for(let z=mask;z;z&=z-1)n++;
        const score=d*d/(n+.05);if(score>best){chosen=i;best=score}}
      const rest=net.filter(i=>i!==chosen),remain=importEdges.filter(id=>links[id].a!==chosen&&links[id].b!==chosen);
      const near=importEdges.filter(id=>links[id].a===chosen||links[id].b===chosen);
      const groups=new Map();for(let b=ms[chosen];b;b&=b-1){const bit=b&-b,im=ms.slice();for(const id of near){const {a,b,rs}=links[id];if(a===chosen){for(const [v,w] of rs)if(v===bit)im[b]&=~w}else{for(const [v,w] of rs)if(w===bit)im[a]&=~v}}
        let sk=adj.get(chosen).map(i=>im[i]).join(',');if(!groups.has(sk))groups.set(sk,{im,w:0});groups.get(sk).w+=nodes[chosen].weights[31-Math.clz32(bit)];}
      for(const {im,w} of groups.values()){terms++;total+=BigInt(w)*calc(rest,im,remain)}
    }
    memo.set(key,total);return outside*total;
  }
  const answer=calc(nodes.map((_,i)=>i),nodes.map(n=>n.initial),links.map((_,i)=>i));
  return{answer:String(answer),calls,memoHits,breaks,terms,states:memo.size,links:links.length};
}

const {R,primes,representatives,record}=prepareDensity(bank,masks);
if(mode==='range'){
  const first=Number(rest[0]),last=Number(rest[1]);
  if(!(0<=first&&first<last&&last<=representatives.length))throw Error('Range bounds');
  const rows=[];
  for(let g=first;g<last;g++){
    const j=representatives[g],both=[false,true].map(u=>networkCounter(R,masks,primes,j,u));
    rows.push({group:g,representative:j,count:both.map(b=>b.answer),states:both.map(b=>b.states)});
  }
  console.log(JSON.stringify({first,last,rows},null,2));
}else if(mode==='aggregate'){
  const partial=rest.flatMap(path=>JSON.parse(readFileSync(path,'utf8')).rows).sort((a,b)=>a.group-b.group);
  if(partial.length!==record.groups)throw Error('Missing or duplicate group');
  const total=[0n,0n];
  partial.forEach((v,i)=>{if(v.group!==i||v.representative!==representatives[i])throw Error('Representative mismatch');
    for(let k=0;k<2;k++)total[k]+=BigInt(v.count[k])*BigInt(record.weight[i][k]);});
  const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
  const fractions=total.map((t,k)=>{const n=BigInt(record.denominators[k]),g=gcd(t,n);return{uncoveredResidues:String(t),eligibleResidues:String(n),uncoveredReducedNumerator:String(t/g),uncoveredReducedDenominator:String(n/g),uncoveredPartsPerMillion:String(t*1000000000000000000n/n)+'e-12'}});
  console.log(JSON.stringify({base:record.base,networkGroups:record.groups,liveBase:record.liveBase,allMasked:fractions[0],primeCompatibleMasked:fractions[1]},null,2));
}else throw Error('Expected range or aggregate');
