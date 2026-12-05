// node two-exceptions-seven.mjs five-seven-mixed-primitive-parts.json doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
const PROOFS={
  "13177": [
    [
      "61",
      1,
      "2"
    ],
    [
      "3",
      3,
      "3"
    ]
  ],
  "32491": [
    [
      "19",
      2,
      "2"
    ]
  ],
  "55009": [
    [
      "191",
      1,
      "2"
    ],
    [
      "3",
      2,
      "2"
    ]
  ],
  "67957": [
    [
      "809",
      1,
      "2"
    ]
  ],
  "158573": [
    [
      "1367",
      1,
      "2"
    ]
  ],
  "243479": [
    [
      "79",
      1,
      "2"
    ],
    [
      "67",
      1,
      "2"
    ]
  ],
  "666811": [
    [
      "239",
      1,
      "2"
    ],
    [
      "31",
      1,
      "2"
    ]
  ],
  "1339069": [
    [
      "739",
      1,
      "2"
    ],
    [
      "151",
      1,
      "2"
    ]
  ],
  "1794589": [
    [
      "463",
      1,
      "2"
    ],
    [
      "19",
      1,
      "2"
    ]
  ],
  "53445913": [
    [
      "13177",
      1,
      "2"
    ]
  ],
  "76902583": [
    [
      "55009",
      1,
      "2"
    ]
  ],
  "109565551": [
    [
      "243479",
      1,
      "2"
    ]
  ],
  "657393307": [
    [
      "109565551",
      1,
      "2"
    ]
  ],
  "1837202669": [
    [
      "1339069",
      1,
      "2"
    ]
  ],
  "5449038756620509": [
    [
      "67957",
      1,
      "2"
    ],
    [
      "2141",
      1,
      "2"
    ]
  ],
  "28806235201": [
    [
      "666811",
      1,
      "2"
    ]
  ],
  "1382699289649": [
    [
      "28806235201",
      1,
      "2"
    ]
  ],
  "75962936554992482473201": [
    [
      "1382699289649",
      1,
      "2"
    ]
  ],
  "108944170944009875978306751482234414702393": [
    [
      "75962936554992482473201",
      1,
      "2"
    ]
  ],
  "2373982737211": [
    [
      "76902583",
      1,
      "2"
    ]
  ],
  "1364538665069978822559738314501677743735559261": [
    [
      "657393307",
      1,
      "2"
    ],
    [
      "53445913",
      1,
      "2"
    ],
    [
      "1794589",
      1,
      "2"
    ]
  ]
};
const HINTS={
  "686": [
    "1837202669",
    "7197108309638972949020920202934083308037422199"
  ],
  "1372": [
    "5449038756620509",
    "108944170944009875978306751482234414702393"
  ],
  "2058": [
    "2373982737211",
    "1364538665069978822559738314501677743735559261",
    "236738594118002062985369671622202815290141553094185076152490989341"
  ],
  "4116": [
    "555521159728553831524812356662628353827470017073813586000727458388034004464731472996843393464586739740048753"
  ]
};
const S=1n<<72n;
const ceil=(a,b)=>(a+b-1n)/b;
function check(ok,msg){if(!ok)throw Error(msg)}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function pow(a,b,n){let z=1n;for(;b;b/=2n,a=a*a%n)if(b%2n)z=z*a%n;return z}
function prime(n,proven){
 if(n<10000n){check(n>=2n,'bad small');for(let i=2n;i*i<=n;i++)check(n%i!==0n,'composite small');return}
 if(proven.has(String(n)))return;
 const rows=PROOFS[String(n)];check(!!rows,'missing certificate');
 let F=1n;const qs=new Set;
 for(const [q,k,base] of rows){
  check(!qs.has(q)&&Number.isSafeInteger(k)&&k>0,'bad exponent');qs.add(q);
  const r=BigInt(q),a=BigInt(base);check(r<n,'nondecreasing descent');prime(r,proven);
  F*=r**BigInt(k);check((n-1n)%F===0n,'not a divisor');
  check(pow(a,n-1n,n)===1n&&gcd(pow(a,(n-1n)/r,n)+n-1n,n)===1n,'Pocklington');
 }
 check(F*F>n,'insufficient Pocklington coverage');proven.add(String(n));
}
function cost(Q,p){
 let a=0n,b=16n*S;while(a+1n<b){const c=(a+b)/2n;if(c**3n*Q**4n>=864n*S**3n)b=c;else a=c}
 const s=ceil(48n*S,p),m=s>b?s:b,lin=ceil(2n*S,Q);return m<lin?m:lin;
}
function fib(n){let a=0n,b=1n;while(n-->0)[a,b]=[b,a+b];return a}
function count(rem,B){let n=0;while(rem>=B){n++;rem/=B}return n}
function peak(Q,p){
 const f=[0n,1n];for(let i=2;i<=12*Q;i++)f.push((f[i-1]+f[i-2])%p);
 const peaks=[];
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  const ys=Array.from({length:Q},(_,k)=>f[2*g+12*k]**2n%p),hist=new Map;let m=0;
  for(let i=0;i<Q;i++)for(const y of ys){const z=(f[2*h+12*i]+y)%p,c=(hist.get(z)||0)+1;hist.set(z,c);if(c>m)m=c}
  peaks.push(m)
 }return peaks;
}
function histogramBound(N,p,phases,prefix,step,count,bits=17){
 const f=[0n,1n];for(let i=2;i<=prefix;i++)f.push((f[i-1]+f[i-2])%p);
 const size=2**bits,mask=size-1,mb=BigInt(mask),xi=[],yi=[];
 function low(i,arr,square){if(!arr[i]){arr[i]=new Uint32Array(count);for(let k=0;k<count;k++){
 const z=f[i+step*k],v=square?(z*z)%p:z;arr[i][k]=Number(v&mb)
 }}return arr[i]}
 const shift=Number(p&mb),maxima=[];
 for(const ph of phases){const hist=new Uint32Array(size);for(const [a,b] of ph){
 const xx=low(a,xi,false),yy=low(b,yi,true);for(const x of xx)for(const y of yy)hist[(x+y)&mask]++
 }let best=0;for(let i=0;i<size;i++){const r=hist[i]+hist[(i+shift)&mask];if(r>best)best=r}maxima.push(best)}
 return maxima;
}
function powerState(k,p){let a=0n,b=1n;for(const s of k.toString(2)){const c=a*(2n*b-a+p)%p,d=(a*a+b*b)%p;if(s==='0'){a=c;b=d}else{a=d;b=(c+d)%p}}return a===0n&&b===1n}
function sevenScan(j,bits=18){const q=7,Q=q**j,B=Q*2**bits,small=[];
 if(!Number.isSafeInteger(B))throw Error('inadmissible floating range');
 for(let f=2;f<=400;f++){if(!small.some(x=>f%x===0))small.push(f)}
 const rows=[];for(const m of [1,3])for(const v of [1,2]){const D=(2**v)*m*Q,seqs=v===1?[D+1]:[D+1,D/2-1];
 for(const start of seqs){const nmax=Math.floor((B-start)/D),blocked=new Uint8Array(nmax+1);
 for(const f of small)if(D%f!==0){let n=0;while((start%f+(D%f)*n)%f!==0)n++;for(;n<=nmax;n+=f)blocked[n]=1}
 let tested=0;const hits=[];for(let k=0;k<=nmax;k++){if(blocked[k])continue;const mask=start+D*k,split=mask%5===1||mask%5===4;if((start===D+1)!==split)continue;tested++;if(powerState(D,BigInt(mask)))hits.push(String(mask))}
 rows.push({D,start,candidates:nmax+1,tested,hits});
 }}
 const k=(20n+21n*BigInt(Q-Q/q))/(5n*BigInt(BigInt(B).toString(2).length-1));let charge=k*cost(BigInt(Q),BigInt(B));
 for(const row of rows)for(const p of row.hits)charge+=cost(BigInt(Q),BigInt(p));
 return {j,Q,B,rows,k:String(k),charge:String(charge)}
}function run(table,receipt){
 const base=receipt.q57.find(x=>x.q===7),cert=new Set,phases=Array.from({length:36},(_,i)=>[[2*Math.floor(i/6),2*(i%6)]]);
 let survive=BigInt(base.survive);const rows=[];
 for(const r of table.items.filter(x=>x.q===7&&x.j===3)){
  const Q=7n**3n,B=BigInt(r.trial_cutoff+1),D=r.true_period,info=[];
  const known=r.explicit_primes.map(BigInt);let old=BigInt(r.extra_prime_quota)*cost(Q,B);
  for(const p of known)old+=cost(Q,p);
  let remain=BigInt(r.residual);const fresh=[...known.map(p=>({p,certified:true,credited:'earlier_exact_catalog'}))];
  for(const s of HINTS[D]){const p=BigInt(s);check(remain%p===0n,'not a factor');while(remain%p===0n)remain/=p;
   if(p<10000n||PROOFS[s]){prime(p,cert);fresh.push({p,certified:true,credited:'new_prime_certificate'})}
   else fresh.push({p,certified:false,credited:'upper_slot_quota'});
  }
  let total=BigInt(count(remain,B))*cost(Q,B);
  for(const item of fresh){const p=item.p;
   if(item.certified){const h=histogramBound(Number(Q),p,phases,12*Number(Q),12,Number(Q),17),a=ceil(BigInt(Math.max(...h))*S,Q*Q);
    const price=a<cost(Q,p)?a:cost(Q,p);total+=price;info.push({p:String(p),credited:item.credited,peaks:h,charge:String(price)})}
   else{const k=count(p,B);total+=BigInt(k)*cost(Q,B);info.push({p:String(p),credited:item.credited,slots:k})}
  }
  const saving=old>total?old-total:0n;survive+=saving;rows.push({D,remaining:String(remain),info,saving:String(saving)});
 }
 const scans=[];for(let j=4;j<=12;j++){
  const r=sevenScan(j),old=j===4?BigInt(receipt.sevenFourth.upper):BigInt(base.general.find(x=>x[0]===j)[1]);
  const d=old-BigInt(r.charge);if(d>0n)survive+=d;scans.push({...r,saving:String(d>0n?d:0n)});
 }
 check(49n*survive>16n*S,'one exponent larger than one is possible');
 return {scale:String(S),earlier:base.survive,new_survival:String(survive),rows,scans,pocklington_nodes:cert.size};
}
const [tab,previous]=process.argv.slice(2).map(p=>JSON.parse(readFileSync(p,'utf8')));console.log(JSON.stringify(run(tab,previous),null,2));
