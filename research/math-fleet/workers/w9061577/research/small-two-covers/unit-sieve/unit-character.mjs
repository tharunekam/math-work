import { readFileSync } from 'node:fs';

function unitSieve(field,primes,M=120,signs=null) {
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),mod=(x,p)=>(x%p+p)%p;
 const factors=n=>{let f=[];for(let p=2;p*p<=n;p++){if(n%p===0){f.push(p);while(n%p===0)n/=p;}}if(n>1)f.push(n);return f;};
 const rank=(rows,l)=>{if(!rows.length)return 0;const A=rows.map(r=>r.map(x=>mod(x,l)));let k=0;
   for(let c=0;c<A[0].length&&k<A.length;c++){
     let i=k;while(i<A.length&&!A[i][c])i++;if(i===A.length)continue;[A[k],A[i]]=[A[i],A[k]];
     for(let t=k+1;t<A.length;t++){const a=A[k][c],b=A[t][c];for(let j=c;j<A[t].length;j++)A[t][j]=mod(a*A[t][j]-b*A[k][j],l);}k++;}return k;};
 const chars=new Map(factors(M).map(l=>[l,[]])),rules=[];
 const numMod=(x,p)=>Number((BigInt(x)%BigInt(p)+BigInt(p))%BigInt(p));
 for(const [p,roots] of primes){
   if(!Number.isSafeInteger(p)||p>100000||p<3||factors(p).join(',')!==String(p))throw Error('prime');
   const m=gcd(p-1,M);if(m<2||!roots.length)continue;
   const log=new Int32Array(p);log.fill(-1);
   let generator=2;
   for(;generator<p;generator++){let v=1,k=0;do{v=v*generator%p;k++;}while(v!==1);if(k===p-1)break;}
   let v=1;for(let i=0;i<p-1;i++){log[v]=i;v=v*generator%p;}
   const rec=roots.map(([r,u,v,t])=>{if([u,v,t].some(x=>x<1||x>=p))throw Error('nonunit');
     return[r,log[u],log[v],log[t]];});
   for(const[l,kept]of chars){if(m%l)continue;const desired=l===2?3:2;if(kept.length===desired)continue;
     for(const[r,u,v]of rec){const vec=l===2?[(p-1)/2,u,v]:[u,v];
       if(rank([...kept.map(x=>x.v),vec],l)>kept.length)kept.push({p,r,v:vec.map(x=>x%l)});if(kept.length===desired)break;}}
   const F=field.F.map(x=>numMod(x,p)),H=numMod(field.h,p),L=numMod(field.L,p);
   if(!H||!L)throw Error('bad input prime for primitive norm');
   const table=new Map();for(let t=1;t<p;t++){const t2=t*t%p,t4=t2*t2%p;if(!table.has(t4))table.set(t4,[]);table.get(t4).push(t);}
   const sig=new Set();let pointCount=0;
   const encode=digits=>digits.reduce((n,v)=>n*m+v,0);
   if(!Number.isSafeInteger(m**roots.length))throw Error('signature exceeds exact range');
   for(let i=0;i<=p;i++){
     const x=i===p?1:i,ff=i===p?F[0]:F.reduce((v,c)=>(v*x+c)%p,0);
     if(ff===0)continue;
     let k=mod(log[H]-log[ff],p-1);if(k%gcd(4,p-1))continue;
     // Find the fourth powers that normalize this projective value to H.
     // pow(g,k) is H/ff. Square-and-multiply uses small prime residues.
     let g=generator,power=1;while(k){if(k&1)power=power*g%p;g=g*g%p;k=Math.floor(k/2);}
     for(const t of table.get(power)||[]){const s=i===p?t:t*x%p,den=i===p?0:t;
       const digits=rec.map(([r,u,v,a])=>{const z=mod(L*s-r*den,p);if(!z)throw Error('zero norm coordinate');return mod(log[z]-a,m);});
       sig.add(encode(digits));pointCount++;}
   }
   const alive=new Uint8Array(2*m*m);let n=0;
   for(let sign=0;sign<2;sign++)for(let a=0;a<m;a++)for(let b=0;b<m;b++){
     const digits=rec.map(([r,u,v,t])=>mod(sign*((p-1)/2)+u*a+v*b,m));
     if(sig.has(encode(digits))){alive[(sign*m+a)*m+b]=1;n++;}
   }
   if(n<alive.length)rules.push({p,m,alive,fraction:n/alive.length,roots:rec.length,n,pointCount});
 }
 for(const[l,rs]of chars){if(rs.length!==(l===2?3:2))throw Error('unit quotient not certified at '+l);}
 rules.sort((a,b)=>a.fraction-b.fraction||a.p-b.p);
 let pairs=[];for(let s=0;s<2;s++)for(let a=0;a<M;a++)for(let b=0;b<M;b++){
   if(signs && M%2===0 && signs[2]*signs[0]**(a%2)*signs[1]**(b%2)!==signs[3])continue;
   pairs.push([s,a,b]);
 }
 const passes=[];
 for(const r of rules){const n=pairs.length;pairs=pairs.filter(([s,a,b])=>r.alive[(s*r.m+a%r.m)*r.m+b%r.m]);
   if(pairs.length<n)passes.push({p:r.p,m:r.m,linearRoots:r.roots,allowedPairs:r.n,affineSolutions:r.pointCount,remaining:pairs.length});
   if(!pairs.length)break;}
 return{M,rankCertificates:Object.fromEntries(chars),initial:2*M*M,survivors:pairs.length,first:pairs.slice(0,12),passes};
}

function control(){
 const F=[1,-1,-1,-1,1],list=[];
 for(let n=2;n<1400;n++)if(list.every(p=>n%p!==0))list.push(n);
 function one(h,alpha){
   const primes=[];
   for(const p of list){
     if(p===2||p===3||p===13||h%p===0)continue;
     const r=[];
     for(let x=0;x<p;x++){
       if((F.reduce((a,b)=>(a*x+b)%p,0)+p)%p===0)r.push([x,x,(x+p-1)%p,alpha(x)%p]);
     }
     if(r.length)primes.push([p,r]);
   }
   return unitSieve({F,L:1,h},primes,120,[1,-1,1,1]);
 }
 const positive=one(1,()=>1),negative=one(9,x=>1+x*x);
 if(positive.survivors!==4||negative.survivors!==0)throw Error('control mismatch');
 return {positive,negative};
}
if(process.argv[2]==='--control'){
 console.log(JSON.stringify(control(),null,2));
}else{
 const text=readFileSync(process.argv[2],'utf8'),M=Number(process.argv[3]??120);
 if(!Number.isSafeInteger(M)||M<2||M>1500)throw Error('unsupported M');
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
 console.log(JSON.stringify({field,primeRows:primes.length,signs,result:unitSieve(field,primes,M,signs)},null,2));
}
