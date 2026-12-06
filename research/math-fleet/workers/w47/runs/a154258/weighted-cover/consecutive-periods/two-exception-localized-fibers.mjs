// Run: node two-exception-localized-fibers.mjs two-exception-prime-support.mjs two-weighted-exceptions.mjs two-exception-characteristic-costs.json two-exception-prime-support-results.json two-exception-census.json at-least-two-exceptional.json coupled-ternary-towers.json doubled-prime-power-towers.json
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
function pieces(q,primes,p,T,base){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 const gcd=(a,b)=>b?gcd(b,a%b):a,Q=q===3?81:125,O=T/gcd(T,12),B=O&-O;if(O!==B*q)throw Error('unsupported ordinary order');
 const N=Q*Q,den=BigInt(q*q),depth=q===3?6:5,A=BigInt(p),F=[0n,1n];for(let i=2;i<12*O;i++)F.push((F[i-1]+F[i-2])%A);
 const bigFib=primes.map(s=>{const P=BigInt(s),f=[0n,1n];for(let i=2;i<12*Q;i++)f.push((f[i-1]+f[i-2])%P);return [P,f]});
 const normalized=BigInt(base.survive),charge=ceil(BigInt(base.lower)*S,BigInt(N))-normalized;
 const ans=[],cost=[new Map,new Map];let runs=0,totalnodes=0;
 function countBits(mask){let k=0;while(mask){k++;mask&=mask-1}return k}
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  if(h%3===0&&g%3===0)continue;const phase=6*h+g,par=Number((h%3)*(g%3)!==0),groups=new Map,ys=Array.from({length:O},(_,j)=>F[2*g+12*j]**2n%A);
  const original=normalized+BigInt(base.cells[phase][0]-base.lower)*S/BigInt(N);
  for(let i=0;i<O;i++)for(let j=0;j<O;j++){
    const r=String((F[2*h+12*i]+ys[j])%A),b=(i%B)*B+j%B,z=(i%q)*q+j%q;
    const row=groups.get(r)??new Uint32Array(B*B);row[b]|=1<<z;groups.set(r,row);
  }
  const active=new Set;for(const bs of groups.values())for(const m of bs)if(m&&countBits(m)>=(q===3?2:3))active.add(m);
  const table=[],freq=[];for(const [P,f] of bigFib){const t=new Uint16Array(N),cat=new Map,yy=Array.from({length:Q},(_,k)=>f[2*g+12*k]**2n%P);let pos=0;
    for(let i=0;i<Q;i++)for(let k=0;k<Q;k++){let z=f[2*h+12*i]+yy[k];if(z>=P)z-=P;let id=cat.get(z);if(id===undefined){id=cat.size;cat.set(z,id)}t[pos++]=id}table.push(t);freq.push(new Uint16Array(cat.size))
  }
  const source=Uint16Array.from({length:N},(_,i)=>i),tag=Uint32Array.from(source,i=>1<<((Math.floor(i/Q)%q)*q+((i%Q)%q)));
  const prices=new Map,phaseRows=[];for(const m of active){
   let best=N,nodes=0;
   function visit(j,live){nodes++;const caps=[];for(let t=j;t<table.length;t++){const f=freq[t];f.fill(0);let hi=0;for(const i of live){const x=++f[table[t][i]];if(x>hi)hi=x}caps.push(hi)}
    const sum=caps.reduce((a,b)=>a+b,0);if(live.length-sum>=best)return;if(j===depth||live.length===0){best=Math.max(0,live.length-sum);return}
    const tail=sum-caps[0],opts=[];for(let z=0;z<freq[j].length;z++)if(freq[j][z]&&live.length-freq[j][z]-tail<best)opts.push([freq[j][z],z]);opts.sort((a,b)=>b[0]-a[0]);
    for(const [n,z] of opts){if(live.length-n-tail>=best)break;visit(j+1,live.filter(i=>table[j][i]!==z))}
   }
   visit(0,source.filter(i=>(tag[i]&m)===0));const upper=BigInt(countBits(m))*S/den+1n,outside=max(0n,BigInt(best)*S/BigInt(N)-charge);
   const ratio=ceil(upper*S,upper+outside);prices.set(m,ratio);phaseRows.push([m,best,nodes]);totalnodes+=nodes;runs++
  }
  ans.push([phase,phaseRows]);
  for(const [r,bs] of groups){const list=cost[par].get(r)??[];for(const m of bs)if(m!==0){const prior=min(S,ceil(BigInt(countBits(m))*S*S,den*original));
   list.push(min(prior,prices.get(m)??S))}cost[par].set(r,list)}
 }
 const bound=cost.map((map,k)=>{let best=0n,rbest='';const cap=BigInt(16*B*B)*BigInt(base.binary[k]);for(const [r,ls] of map){
  ls.sort((a,b)=>a>b?-1:a<b?1:0);let rem=cap,num=0n;for(const v of ls){if(!rem)break;const w=min(rem,S);num+=v*w;rem-=w}const c=ceil(num,cap);if(c>best){best=c;rbest=r}}
  return {upper:String(best),r:rbest}});
 return {p:String(p),T,q,local_runs:runs,total_nodes:totalnodes,phase_rows:ans,bound}
}
function binaryPhases(){
 const ps=[3,7,23,47,769,1103,2207,3167],N=16,full=Array.from({length:2},()=>[]),fib=ps.map(p=>{const f=[0,1];for(let j=2;j<12*N;j++)f.push((f[j-1]+f[j-2])%p);return f});
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(h%3===0&&g%3===0)continue;const k=Number((h%3)*(g%3)!==0);
 for(let i=0;i<N;i++)for(let j=0;j<N;j++)full[k].push(ps.map((p,pi)=>(fib[pi][2*h+12*i]+fib[pi][2*g+12*j]**2)%p))}
 const opts=[];for(let z=0;z<3*7*23;z++)opts.push([z%3,Math.floor(z/3)%7,Math.floor(z/21)]);
 return full.map(rows=>{const out=opts.map(o=>{const hs=ps.slice(3).map(p=>new Uint16Array(p)),peaks=hs.map(()=>0);let live=0;
 for(const a of rows){if(a[0]===o[0]||a[1]===o[1]||a[2]===o[2])continue;live++;for(let i=3;i<ps.length;i++){const n=++hs[i-3][a[i]];if(n>peaks[i-3])peaks[i-3]=n}}
 return live-peaks.reduce((x,y)=>x+y,0)});if(Math.min(...out)!==1112)throw Error('incompatible binary minimum');return out})
}
function conditionalBinary(p,T,q,loc,base,binary){
 const Z=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 const Q=q===3?81:125,N=Q*Q,B=2,O=B*q,P=BigInt(p),ps=[3,7,23],L=4;const opts=binary[0].map((_,z)=>[z%3,Math.floor(z/3)%7,Math.floor(z/21)]);
 const fib=n=>{const f=[0n,1n];for(let i=2;i<12*Math.max(O,L);i++)f.push((f[i-1]+f[i-2])%n);return f};
 const counts=m=>{let k=0;while(m){m&=m-1;k++}return k},smallFib=ps.map(p=>fib(BigInt(p))),F=fib(P),u=[new Map,new Map],W=[],nrm=BigInt(base.survive),tail=ceil(BigInt(base.lower)*Z,BigInt(N))-nrm;
 const phaseData=new Map(loc.phase_rows.map(([ph,z])=>[ph,new Map(z.map(([m,b])=>[m,b]))]));
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  if(h%3===0&&g%3===0)continue;const ci=6*h+g,k=Number((h%3)*(g%3)!==0),t=phaseData.get(ci),rho=nrm+BigInt(base.cells[ci][0]-base.lower)*Z/BigInt(N),masks=new Map;
  for(let i=0;i<O;i++)for(let j=0;j<O;j++){const r=String((F[2*h+12*i]+F[2*g+12*j]**2n)%P),b=(i%B)*B+j%B,row=masks.get(r)??new Uint32Array(B*B);row[b]|=1<<((i%q)*q+j%q);masks.set(r,row)}
  for(let b=0;b<B*B;b++){const rows=[];
   for(let i=Math.floor(b/B);i<L;i+=B)for(let j=b%B;j<L;j+=B)rows.push(ps.map((p,l)=>Number((smallFib[l][2*h+12*i]+smallFib[l][2*g+12*j]**2n)%BigInt(p))));
   W[ci*B*B+b]=opts.map(rs=>rows.filter(x=>x.every((v,j)=>v!==rs[j])).length);
  }
  for(const [r,bs] of masks){const cells=u[k].get(r)??[];for(let b=0;b<bs.length;b++){
   const m=bs[b];if(!m)continue;const mc=BigInt(counts(m)),raw=min(Z,ceil(mc*Z*Z,BigInt(q*q)*rho));let value=raw;
   if(t.has(m)){const inside=mc*Z/BigInt(q*q)+1n,outside=max(0n,BigInt(t.get(m))*Z/BigInt(N)-tail);value=min(value,ceil(inside*Z,inside+outside))}
   cells.push([value,ci*B*B+b])}u[k].set(r,cells)}
 }
 return u.map((map,k)=>{const caps=opts.map((o,j)=>16n*BigInt(L*L)*(BigInt(base.binary[k])+(BigInt(binary[k][j]-1112)*Z/4096n)));const output=opts.map(()=>0n);
 for(const [r,rows] of map){rows.sort((a,b)=>a[0]>b[0]?-1:a[0]<b[0]?1:0);
  for(let j=0;j<opts.length;j++){let rem=caps[j],num=0n;for(const [v,b] of rows){if(rem<=0n)break;const x=min(rem,BigInt(W[b][j])*Z);rem-=x;num+=v*x}const cost=ceil(num,caps[j]);if(cost>output[j])output[j]=cost}}
 return {upper:String(output.reduce(max)),conditional:output.map(String)}
 })
}
function run(previousSource,weighted,first,prior,census,one,tern,odd){
 const hash=s=>createHash('sha1').update('blob '+Buffer.byteLength(s)+'\0').update(s).digest('hex');
 if(hash(previousSource)!=='3494822dd398fa2518a9cfea9bcfa01b898fd617'||hash(weighted)!=='38cdd9366b4fcf09af92a8bd4592814af35d31bb')throw Error('source mismatch');
 const sieve=new Function(previousSource.slice(previousSource.indexOf('function sievePairs('),previousSource.indexOf('function run(weighted,'))+';return sievePairs')();
 const binary=binaryPhases(),a=tern.joint,b=odd.joint.find(x=>x.q===5),rows=[],updated=[];
 for(const [q,ps,p,T,cells,d] of [[3,a.primes,'107',72,a,12],[5,b.ps,'41',40,b,20]]){
  const base={...cells,survive:census.survival[q===3?1:2],binary:one.dyadic_survival},actual=pieces(q,ps,p,T,base);rows.push(actual);
  updated.push({p,T,d,bound:conditionalBinary(p,T,q,actual,base,binary)})
 }
 const packet={checked:prior.complete_supports.map(d=>({d})),partial:[]};
 const f={...first,admitted:prior.admitted,all:prior.all,checked:first.checked.map(x=>updated.find(v=>v.p===x.p)??x)};
 const result=sieve(weighted,f,census,one,packet,prior.extra,prior.raw,prior.small);
 return {...result,binary_prefix_lower:binary,localized_odd:rows,prime_costs:updated};
}
const fs=process.argv.slice(2).map(f=>readFileSync(f,'utf8'));console.log(JSON.stringify(run(fs[0],fs[1],...fs.slice(2).map(JSON.parse)),null,2));
