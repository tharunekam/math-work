function audit(data){
 const Q=10n**18n, ceil=(a,b)=>(a+b-1n)/b;
 const cache=new Map();
 function core(n,d){let a=n-d,b=n+d,an=a,bn=b,lo=0n,hi=0n;for(let i=0;i<22;i++){let num=2n*Q*an,den=BigInt(2*i+1)*bn;lo+=num/den;hi+=ceil(num,den);an*=a*a;bn*=b*b}hi+=ceil(2n*Q*an*b*b,45n*bn*(b*b-a*a));return[lo,hi]}
 const ln2=core(2n,1n);
 function log(x){if(cache.has(x))return cache.get(x);let n=BigInt(x),d=1n,k=0n;while(n>=2n*d){d*=2n;k++}let [l,h]=core(n,d),z=[l+k*ln2[0],h+k*ln2[1]];cache.set(x,z);return z}
 function add(a,b){return[a[0]+b[0],a[1]+b[1]]}
 function sub(a,b){return[a[0]-b[1],a[1]-b[0]]}
 function mul(a,n,d=1){n=BigInt(n);d=BigInt(d);if(n<0n)return mul([-a[1],-a[0]],-n,d);let f=x=>x>=0n?x/d:-ceil(-x,d),c=x=>x>=0n?ceil(x,d):-((-x)/d);return[f(a[0]*n),c(a[1]*n)]}
 function pos(a){return[a[0]>0n?a[0]:0n,a[1]>0n?a[1]:0n]}
 const val=a=>a.map(x=>x.toString()), sign=a=>a[0]>0n?1:a[1]<0n?-1:a[0]===0n&&a[1]===0n?0:null;
 const mod=(x,p)=>((x%p)+p)%p, sq=(a,b)=>{let x=a[0]-b[0],y=a[1]-b[1];return ((2*x-y)**2+3*y*y)/4};
 let out=[],count=0,localChecks=0;
 for(let row of data.rows)for(let variant of ["base","pure","cover"]){
 let {A,B,n,K}=row[variant],ps=row.ps,qs=row.qs,N=n*n,bs=qs.map((q,i)=>2*Math.min(q,ps[i]-q)-1),logs=ps.map(log),z=ps.map(()=>0),Ltot=0,fac=new Map();
 for(let a of A)for(let b of B){let L=sq(a,b);Ltot+=L;for(let i=0;i<ps.length;i++)z[i]+=+(L%ps[i]===0);let x=L;for(let p=2;p*p<=x;p++)while(x%p===0){x/=p;if(p%3===1)fac.set(p,(fac.get(p)||0)+1)}if(x>1&&x%3===1)fac.set(x,(fac.get(x)||0)+1)}
 if(Ltot!==row[variant].sum||z.some((t,i)=>t!==row[variant].Z[i]))throw Error("replay");
 let meanB=[0n,0n];for(let [p,e] of fac)meanB=add(meanB,mul(log(p),e,4*N));
 let meanL=mul(sub(log(Ltot),log(N)),1,4);
 let widthTerms=logs.map((l,i)=>mul(l,N-z[i],N*bs[i]));
 // Local reciprocal masses from residue histograms, not exact distance equality.
 let sides=[];
 for(let [pins,targets] of [[A,B],[B,A]]){
 let terms=[];for(let i=0;i<ps.length;i++){
  let p=ps[i], rr=[];for(let u=0;u<p;u++)if(mod(u*u+u+1,p)===0)rr.push(u);let [s,t]=rr,[U,V]=row.strips[i].map(x=>new Set(x)), proj=a=>[mod(a[0]+s*a[1],p),mod(a[0]+t*a[1],p)], ta=targets.map(proj), mass=[0n,0n],hist={};
  for(let a of pins){let [u,v]=proj(a), rc=Array(p).fill(0),lc=Array(p).fill(0);for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(U.has(x)!==V.has(y)){let d=mod((x-u)*(y-v),p);rc[d]++}for(let [x,y] of ta)lc[mod((x-u)*(y-v),p)]++;
   for(let l=1;l<p;l++)if(lc[l]){if(rc[l]===0||rc[l]>bs[i])throw Error("local bound");localChecks++;hist[rc[l]]=(hist[rc[l]]||0)+lc[l];mass=add(mass,mul(logs[i],lc[l],N*rc[l]))}
  }
  if(Object.values(hist).reduce((a,b)=>a+b,0)!==N-z[i])throw Error("nonzero census");terms.push(mass)
 }sides.push(terms)
 }
 let denom=terms=>sub(terms.reduce(add,[0n,0n]),meanB);
 let coarseD=sub(widthTerms.reduce(add,[0n,0n]),meanL),exactD=denom(widthTerms),pinD=sides.map(denom);
 function test(terms,k,mean){let s=[0n,0n];for(let i=0;i<ps.length;i++)s=add(s,pos(sub(terms[i],mul(logs[i],k,n))));return sub(sub(s,mean),mul(sub(log(n+k),log(k)),k,n))}
 let caps=[0,0,0,0], positives=[0,0,0,0], ambiguous=0,tests=[];
 for(let k=1;k<=n;k++){let ints=[test(widthTerms,k,meanL),test(widthTerms,k,meanB),test(sides[0],k,meanB),test(sides[1],k,meanB)];for(let i=0;i<4;i++){count++;let s=sign(ints[i]);if(s===1){caps[i]=Math.max(caps[i],k);positives[i]++;if(k>=K)throw Error("actual palette excluded")}else if(s===null)ambiguous++}if(k<=3)tests.push({k,intervals:ints.map(val)})}
 out.push({ps,n,K,variant,coarseDen:val(coarseD),splitDen:val(exactD),pinDen:pinD.map(val),caps,positives,ambiguous,tests})
 }
 return {classification:"RESEARCH_ONLY",scale:Q.toString(),interval_method:"22-term atanh series after exact power-of-two range reduction; lower floors, upper ceilings plus exact rational tail; all comparisons integer",rows:out,summary:{cases:out.length,candidate_tests:count,local_nonzero_residue_checks:localChecks,positive_split:out.filter(x=>BigInt(x.splitDen[0])>0n).length,positive_pin:out.filter(x=>x.pinDen.some(a=>BigInt(a[0])>0n)).length,positive_coarse:out.filter(x=>BigInt(x.coarseDen[0])>0n).length,pin_strict:out.filter(x=>Math.max(x.caps[2],x.caps[3])>x.caps[1]).length,split_strict:out.filter(x=>x.caps[1]>x.caps[0]).length,positive_candidate_tests:out.reduce((s,x)=>s+x.positives.reduce((a,b)=>a+b,0),0),uncertain:out.reduce((s,x)=>s+x.ambiguous,0),max_excluded:Math.max(...out.flatMap(x=>x.caps))}}
}
console.log(JSON.stringify(audit(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
