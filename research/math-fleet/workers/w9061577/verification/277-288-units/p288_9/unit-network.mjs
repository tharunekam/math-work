import {readFileSync} from 'node:fs';

function exponentNetwork(field, primes, signs, limit=240) {
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const mod=(a,n)=>((a%n)+n)%n;
  const primeFactors=n=>{const out=[];for(let p=2;p*p<=n;p++)if(n%p===0){out.push(p);while(n%p===0)n/=p;}if(n>1)out.push(n);return out;};
  const reduce=(x,p)=>Number((BigInt(x)%BigInt(p)+BigInt(p))%BigInt(p));
  function rank(rows,l) {
    const mat=rows.map(row=>row.map(v=>mod(v,l)));
    let k=0;
    for(let j=0;mat.length&&j<mat[0].length&&k<mat.length;j++) {
      let i=k;while(i<mat.length&&!mat[i][j])i++;
      if(i===mat.length)continue;
      [mat[k],mat[i]]=[mat[i],mat[k]];
      for(let t=k+1;t<mat.length;t++) {
        const a=mat[k][j],b=mat[t][j];
        for(let h=j;h<mat[t].length;h++)mat[t][h]=mod(a*mat[t][h]-b*mat[k][h],l);
      }
      k++;
    }
    return k;
  }
  const chars=new Map(),raw=[],seen=new Set();
  for(const [p,rows] of primes) {
    if(!Number.isSafeInteger(p)||p>100000||p<3||primeFactors(p).join(',')!==String(p)||seen.has(p))throw Error('bad prime');
    seen.add(p);
    const factors=primeFactors(p-1),log=new Int32Array(p);
    let g=2;
    for(;g<p;g++) {
      let z=1,k=0;do{z=z*g%p;k++;}while(z!==1);
      if(k===p-1)break;
    }
    let z=1;for(let k=0;k<p-1;k++){log[z]=k;z=z*g%p;}
    const roots=rows.map(([r,u,v,a])=>{
      if([r,u,v,a].some(x=>!Number.isSafeInteger(x)||x<0||x>=p)||!u||!v||!a)throw Error('bad embedding');
      return[r,log[u],log[v],log[a]];
    });
    if(new Set(roots.map(x=>x[0])).size!==roots.length)throw Error('duplicate embedding');
    for(const l of factors) {
      if(!chars.has(l))chars.set(l,[]);
      const cert=chars.get(l),dim=l===2?3:2;
      for(const [r,u,v] of roots) {
        if(cert.length===dim)break;
        const vec=(l===2?[(p-1)/2,u,v]:[u,v]).map(x=>x%l);
        if(rank([...cert.map(x=>x.v),vec],l)>cert.length)cert.push({p,r,v:vec});
      }
    }
    raw.push({p,g,log,roots});
  }
  const supported=new Set([...chars].filter(([l,rows])=>rows.length===(l===2?3:2)).map(([l])=>l));
  const rules=[]; const enc=(sign,a,b,m)=>(sign*m+a)*m+b;
  function rescale(code,n,d) {
    const b=code%n, a=Math.floor(code/n)%n, sign=Math.floor(code/(n*n));
    return enc(sign,a%d,b%d,d);
  }
  for(const {p,log,roots} of raw) {
    if(!roots.length)continue;
    let smooth=p-1;
    for(const l of primeFactors(p-1))if(!supported.has(l))while(smooth%l===0)smooth/=l;
    const divisors=[];for(let d=2;d<=Math.min(limit,smooth);d++)if(smooth%d===0)divisors.push(d);
    const maximal=divisors.filter(d=>!divisors.some(e=>e>d&&e%d===0));
    if(!maximal.length)continue;
    const F=field.F.map(x=>reduce(x,p)),H=reduce(field.h,p),L=reduce(field.L,p);
    if(!L||!H)throw Error('bad field modulus');
    const fourth=Array.from({length:p},()=>[]);
    for(let t=1;t<p;t++){const q=t*t%p;fourth[log[q*q%p]].push(t);}
    const solutions=[];
    for(let x=0;x<=p;x++) {
      const f=x===p?F[0]:F.reduce((s,c)=>(s*x+c)%p,0);
      if(!f)continue;
      for(const t of fourth[mod(log[H]-log[f],p-1)]) {
        const s=x===p?t:t*x%p,den=x===p?0:t;
        solutions.push(roots.map(([r,u,v,a])=>{
          const e=mod(L*s-r*den,p);if(!e)throw Error('nonunit source');
          return mod(log[e]-a,p-1);
        }));
      }
    }
    for(const m of maximal) {
      const numeric=Number.isSafeInteger(m**roots.length);
      const sig=vs=>numeric?vs.reduce((n,x)=>n*m+mod(x,m),0):vs.map(x=>mod(x,m)).join(',');
      const values=new Set(solutions.map(sig)),allowed=[];
      for(let sign=0;sign<2;sign++)for(let a=0;a<m;a++)for(let b=0;b<m;b++) {
        if(signs && m%2===0 && signs[2]*signs[0]**(a%2)*signs[1]**(b%2)!==signs[3])continue;
        if(values.has(sig(roots.map(([r,u,v])=>sign*((p-1)/2)+u*a+v*b))))allowed.push(enc(sign,a,b,m));
      }
      if(allowed.length<2*m*m)rules.push({p,m,allowed,points:solutions.length,initial:allowed.length});
    }
  }
  rules.sort((a,b)=>a.allowed.length/(a.m*a.m)-b.allowed.length/(b.m*b.m)||a.p-b.p||a.m-b.m);
  const initialRules=rules.map(({p,m,initial,points})=>({p,m,initial,points}));
  const needed=new Set(rules.flatMap(r=>primeFactors(r.m)));
  const certificates=Object.fromEntries([...needed].sort((a,b)=>a-b).map(l=>[l,chars.get(l)]));
  const steps=[];let change=true;
  function answer(empty) {
    return {limit,rankCertificates:certificates,initialRules,steps,
            contradiction:empty?{p:empty.p,m:empty.m}:null,
            remaining:rules.map(({p,m,allowed})=>[p,m,allowed.length])};
  }
  for(const r of rules)if(!r.allowed.length)return answer(r);
  while(change) {
    change=false;
    for(const b of rules) {
      const support=new Map();
      for(const a of rules) {
        if(a===b)continue;
        const d=gcd(a.m,b.m);
        if(!support.has(d))support.set(d,new Set(b.allowed.map(s=>rescale(s,b.m,d))));
        const exists=support.get(d);
        if(exists.size===2*d*d)continue;
        const before=a.allowed.length;
        a.allowed=a.allowed.filter(x=>exists.has(rescale(x,a.m,d)));
        if(a.allowed.length<before) {
          steps.push({source:[b.p,b.m],target:[a.p,a.m],gcd:d,before,after:a.allowed.length});
          change=true;if(!a.allowed.length)return answer(a);
        }
      }
    }
  }
  return answer(null);
}

if (process.argv.length < 3) throw Error('usage: node unit-network.mjs PARI.log [ceiling]');
{
 const text=readFileSync(process.argv[2],'utf8'),limit=Number(process.argv[3]??180);
 if(!Number.isSafeInteger(limit)||limit<2||limit>1000)throw Error('modulus ceiling must be 2..1000');
 let field=null,signs=null,done=false;
 const primes=[],seen=new Set();
 for(const line of text.split(/\r?\n/)){
   if(line.startsWith('["field",')){
     if(field)throw Error('multiple field headers');
     const m=line.match(/^\["field",\s*\[([\d, -]+)\],\s*(-?\d+),\s*(-?\d+),/);
     if(!m)throw Error('unrecognized field line');
     field={F:m[1].split(',').map(s=>s.trim()),h:m[2],L:m[3]};
     if(field.F.length!==5)throw Error('not quartic');
   }
   if(line.startsWith('["signs",'))signs=JSON.parse(line).slice(1);
   if(line.startsWith('["prime",')){
     const [,p,r]=JSON.parse(line);
     if(seen.has(p)||r.some(([x])=>!Number.isInteger(x)||x<0||x>=p)||
       new Set(r.map(z=>z[0])).size!==r.length)throw Error('invalid prime table');
     seen.add(p);primes.push([p,r]);
   }
   if(line.startsWith('["finished",'))done=true;
 }
 if(!field||!done||!primes.length)throw Error('incomplete exporter log');
 console.log(JSON.stringify({field,primeRows:primes.length,signs,result:exponentNetwork(field,primes,signs,limit)},null,2));

}
