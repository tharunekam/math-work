// node two-exceptions-small-support.mjs doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
const PROOFS={
  "10973": [
    [
      "211",
      1,
      "2"
    ]
  ],
  "13859": [
    [
      "41",
      1,
      "2"
    ],
    [
      "13",
      2,
      "2"
    ]
  ],
  "14431": [
    [
      "37",
      1,
      "2"
    ],
    [
      "13",
      1,
      "2"
    ]
  ],
  "19801": [
    [
      "11",
      1,
      "2"
    ],
    [
      "5",
      2,
      "2"
    ]
  ],
  "20809": [
    [
      "17",
      2,
      "2"
    ]
  ],
  "21701": [
    [
      "31",
      1,
      "2"
    ],
    [
      "7",
      1,
      "2"
    ]
  ],
  "24709": [
    [
      "71",
      1,
      "2"
    ],
    [
      "29",
      1,
      "2"
    ]
  ],
  "30671": [
    [
      "3067",
      1,
      "2"
    ]
  ],
  "32027": [
    [
      "239",
      1,
      "2"
    ]
  ],
  "33757": [
    [
      "97",
      1,
      "2"
    ],
    [
      "29",
      1,
      "2"
    ]
  ],
  "39161": [
    [
      "89",
      1,
      "2"
    ],
    [
      "11",
      1,
      "2"
    ]
  ],
  "43403": [
    [
      "21701",
      1,
      "2"
    ]
  ],
  "46183": [
    [
      "179",
      1,
      "2"
    ],
    [
      "43",
      1,
      "2"
    ]
  ],
  "89113": [
    [
      "79",
      1,
      "2"
    ],
    [
      "47",
      1,
      "2"
    ]
  ],
  "89909": [
    [
      "19",
      1,
      "2"
    ],
    [
      "13",
      2,
      "2"
    ]
  ],
  "98837": [
    [
      "24709",
      1,
      "2"
    ]
  ],
  "123449": [
    [
      "1187",
      1,
      "2"
    ]
  ],
  "184733": [
    [
      "46183",
      1,
      "2"
    ]
  ],
  "240283": [
    [
      "1907",
      1,
      "2"
    ]
  ],
  "277301": [
    [
      "59",
      1,
      "2"
    ],
    [
      "47",
      1,
      "2"
    ]
  ],
  "307243": [
    [
      "101",
      1,
      "2"
    ],
    [
      "13",
      2,
      "2"
    ]
  ],
  "317483": [
    [
      "14431",
      1,
      "2"
    ]
  ],
  "318271": [
    [
      "103",
      2,
      "2"
    ]
  ],
  "356453": [
    [
      "89113",
      1,
      "2"
    ]
  ],
  "443489": [
    [
      "13859",
      1,
      "2"
    ]
  ],
  "474541": [
    [
      "719",
      1,
      "2"
    ]
  ],
  "641467": [
    [
      "1697",
      1,
      "2"
    ]
  ],
  "1180853": [
    [
      "107",
      1,
      "2"
    ],
    [
      "89",
      1,
      "2"
    ]
  ],
  "2399027": [
    [
      "491",
      1,
      "2"
    ],
    [
      "349",
      1,
      "2"
    ]
  ],
  "2435731": [
    [
      "61",
      1,
      "2"
    ],
    [
      "11",
      3,
      "2"
    ]
  ],
  "4214201": [
    [
      "1109",
      1,
      "2"
    ],
    [
      "19",
      1,
      "2"
    ]
  ],
  "5092337": [
    [
      "318271",
      1,
      "2"
    ]
  ],
  "25250237": [
    [
      "33757",
      1,
      "2"
    ]
  ],
  "30891743": [
    [
      "593",
      1,
      "2"
    ],
    [
      "61",
      2,
      "2"
    ]
  ],
  "40738697": [
    [
      "5092337",
      1,
      "2"
    ]
  ],
  "55453169": [
    [
      "30671",
      1,
      "2"
    ]
  ],
  "57147199": [
    [
      "307243",
      1,
      "2"
    ]
  ],
  "101232653": [
    [
      "356453",
      1,
      "2"
    ]
  ],
  "170299777": [
    [
      "443489",
      1,
      "2"
    ]
  ],
  "261399601": [
    [
      "41",
      1,
      "2"
    ],
    [
      "23",
      1,
      "2"
    ],
    [
      "11",
      1,
      "2"
    ],
    [
      "7",
      1,
      "2"
    ]
  ],
  "363397849": [
    [
      "433",
      1,
      "2"
    ],
    [
      "17",
      2,
      "2"
    ]
  ],
  "505004741": [
    [
      "25250237",
      1,
      "2"
    ]
  ],
  "878516651": [
    [
      "5527",
      1,
      "2"
    ],
    [
      "17",
      2,
      "2"
    ]
  ],
  "1285243511": [
    [
      "32027",
      1,
      "2"
    ],
    [
      "4013",
      1,
      "2"
    ]
  ],
  "1544587151": [
    [
      "30891743",
      1,
      "2"
    ]
  ],
  "3321438017": [
    [
      "2293",
      1,
      "2"
    ],
    [
      "1741",
      1,
      "2"
    ]
  ],
  "4247447779": [
    [
      "9133",
      1,
      "2"
    ],
    [
      "3691",
      1,
      "2"
    ]
  ],
  "97420733208491869044199": [
    [
      "261399601",
      1,
      "2"
    ],
    [
      "39161",
      1,
      "2"
    ]
  ],
  "97415813466381445596089": [
    [
      "39161",
      1,
      "2"
    ],
    [
      "19801",
      1,
      "2"
    ],
    [
      "9901",
      1,
      "2"
    ]
  ],
  "9267522907": [
    [
      "1544587151",
      1,
      "2"
    ]
  ],
  "1135879408779734256195614761": [
    [
      "9267522907",
      1,
      "2"
    ],
    [
      "3803",
      1,
      "2"
    ]
  ],
  "9490559604335963796081847699035385001836615801": [
    [
      "261399601",
      1,
      "2"
    ],
    [
      "474541",
      1,
      "2"
    ],
    [
      "39161",
      1,
      "2"
    ],
    [
      "9901",
      1,
      "2"
    ],
    [
      "661",
      1,
      "2"
    ]
  ],
  "596107814364089": [
    [
      "55453169",
      1,
      "2"
    ]
  ],
  "26744889133": [
    [
      "57147199",
      1,
      "2"
    ]
  ],
  "671040394220849329": [
    [
      "26744889133",
      1,
      "2"
    ]
  ],
  "104600155609": [
    [
      "277301",
      1,
      "2"
    ],
    [
      "31",
      1,
      "2"
    ]
  ],
  "4787332337": [
    [
      "4214201",
      1,
      "2"
    ]
  ],
  "126213229732669": [
    [
      "4787332337",
      1,
      "2"
    ]
  ],
  "10069148777": [
    [
      "43403",
      1,
      "2"
    ],
    [
      "617",
      1,
      "2"
    ]
  ],
  "6086529497": [
    [
      "123449",
      1,
      "2"
    ]
  ],
  "839941070587": [
    [
      "6086529497",
      1,
      "2"
    ]
  ],
  "29741582560754259311": [
    [
      "839941070587",
      1,
      "2"
    ]
  ],
  "17340889195212892399797173": [
    [
      "29741582560754259311",
      1,
      "2"
    ]
  ],
  "498599676163546051": [
    [
      "40738697",
      1,
      "2"
    ],
    [
      "317483",
      1,
      "2"
    ]
  ],
  "904631677874647406183595497": [
    [
      "498599676163546051",
      1,
      "2"
    ]
  ],
  "12750114301": [
    [
      "7561",
      1,
      "2"
    ],
    [
      "73",
      1,
      "2"
    ]
  ],
  "153001371613": [
    [
      "12750114301",
      1,
      "2"
    ]
  ],
  "106205194357": [
    [
      "6701",
      1,
      "2"
    ],
    [
      "6637",
      1,
      "2"
    ]
  ],
  "289908395875829": [
    [
      "3321438017",
      1,
      "2"
    ]
  ],
  "658078658277725444483848541": [
    [
      "289908395875829",
      1,
      "2"
    ]
  ],
  "93974346751": [
    [
      "1201",
      1,
      "2"
    ],
    [
      "19",
      2,
      "2"
    ]
  ],
  "8118307369": [
    [
      "2399027",
      1,
      "2"
    ]
  ],
  "2116581700283842543": [
    [
      "8118307369",
      1,
      "2"
    ]
  ],
  "8918231228697599432036776981984313": [
    [
      "2116581700283842543",
      1,
      "2"
    ]
  ],
  "207466473701356426452671384771995780689986479": [
    [
      "8918231228697599432036776981984313",
      1,
      "2"
    ]
  ],
  "12615632641152025840707529": [
    [
      "170299777",
      1,
      "2"
    ],
    [
      "641467",
      1,
      "2"
    ]
  ],
  "34340322389": [
    [
      "505004741",
      1,
      "2"
    ]
  ]
};
const TABLES={
  "L121": [
    [
      "199"
    ],
    [
      "97420733208491869044199"
    ]
  ],
  "F121": [
    [
      "89"
    ],
    [
      "97415813466381445596089"
    ]
  ],
  "L363": [
    [
      "2",
      "2"
    ],
    [
      "199"
    ],
    [
      "9439"
    ],
    [
      "9901"
    ],
    [
      "2435731"
    ],
    [
      "363397849"
    ],
    [
      "97420733208491869044199"
    ],
    [
      "1135879408779734256195614761"
    ]
  ],
  "F363": [
    [
      "2"
    ],
    [
      "89"
    ],
    [
      "19801"
    ],
    [
      "97415813466381445596089"
    ],
    [
      "9490559604335963796081847699035385001836615801"
    ]
  ],
  "L169": [
    [
      "521"
    ],
    [
      "596107814364089"
    ],
    [
      "671040394220849329"
    ]
  ],
  "F169": [
    [
      "233"
    ],
    [
      "337"
    ],
    [
      "89909"
    ],
    [
      "104600155609"
    ],
    [
      "126213229732669"
    ]
  ],
  "L507": [
    [
      "2",
      "2"
    ],
    [
      "79"
    ],
    [
      "521"
    ],
    [
      "859"
    ],
    [
      "2029"
    ],
    [
      "596107814364089"
    ],
    [
      "671040394220849329"
    ],
    [
      "78860606172081877329818897864636608633384251965253851978285929"
    ]
  ],
  "F507": [
    [
      "2"
    ],
    [
      "233"
    ],
    [
      "337"
    ],
    [
      "1013"
    ],
    [
      "89909"
    ],
    [
      "135721"
    ],
    [
      "10069148777"
    ],
    [
      "104600155609"
    ],
    [
      "126213229732669"
    ],
    [
      "17340889195212892399797173"
    ],
    [
      "904631677874647406183595497"
    ]
  ],
  "L289": [
    [
      "3571"
    ],
    [
      "878516651"
    ],
    [
      "795954394282744053474161101150396077552743674481"
    ]
  ],
  "F289": [
    [
      "577"
    ],
    [
      "1597"
    ],
    [
      "1733"
    ],
    [
      "98837"
    ],
    [
      "101232653"
    ],
    [
      "106205194357"
    ],
    [
      "658078658277725444483848541"
    ]
  ],
  "L867": [
    [
      "2",
      "2"
    ],
    [
      "919"
    ],
    [
      "3469"
    ],
    [
      "3571"
    ],
    [
      "878516651"
    ],
    [
      "93974346751"
    ],
    [
      "207466473701356426452671384771995780689986479"
    ],
    [
      "795954394282744053474161101150396077552743674481"
    ],
    [
      "25079508503804840181134205838507586013443419489649668784179"
    ]
  ],
  "F867": [
    [
      "2"
    ],
    [
      "577"
    ],
    [
      "1597"
    ],
    [
      "1733"
    ],
    [
      "20809"
    ],
    [
      "98837"
    ],
    [
      "1180853"
    ],
    [
      "6376021"
    ],
    [
      "101232653"
    ],
    [
      "106205194357"
    ],
    [
      "12615632641152025840707529"
    ],
    [
      "658078658277725444483848541"
    ],
    [
      "1577321592017158109450513522899099388393094597641506814552471341884857815320857"
    ]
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


function lucasRing(a,e,n){const mod=x=>(x%n+n)%n;function mul(X,Y){const [u,v]=X,[s,t]=Y;return [mod(u*s-v*t),mod(u*t+v*s+a*v*t)]}let r=[1n,0n],b=[0n,1n];for(;e;e/=2n,b=mul(b,b))if(e%2n)r=mul(r,b);return r};function lucasNorm(a,row,n){const x=(row[0]-1n+n)%n,y=row[1];return (x*x+a*x*y+y*y)%n}

function dyCap(D,p) {
 const N=BigInt(D&-D),m=BigInt(D)/N,h=m*N/2n,S=1n<<60n;
 let a=0n,b=16n*S;while(a+1n<b){const c=(a+b)/2n;if(c**3n*h**4n>=3456n*S**3n)b=c;else a=c}
 const x=ceil(48n*S,p),g=x>b?x:b,t=ceil((m===3n?9n:4n)*g,4n),r=ceil((m===3n?3n:4n)*S,N);return t<r?t:r;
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
const dyPhases=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]];
function run(receipt){
 const certified=new Set,results=[],phases=Array.from({length:36},(_,i)=>[[2*Math.floor(i/6),2*(i%6)]]);
 for(const q of [11,13,17]){
  const Q=q*q,old=receipt.other_finite.find(r=>r.q===q),layer=old.layers.find(l=>l.Q===String(Q)),rows=[];let total=0n;
  for(const [mult,n,sequence] of [[2,Q,'L'],[4,Q,'F'],[6,3*Q,'L'],[12,3*Q,'F']]){
   const D=mult*Q,table=TABLES[sequence+n],tr=layer.trials.find(x=>x.m*(2**x.v)*Q===D),pieces=[];
   let whole=1n;for(const [s,e] of table)whole*=BigInt(s)**BigInt(e??1);
   const f=fib(n),number=sequence==='F'?f:2n*fib(n+1)-f;check(whole===number,'factor product');
   for(const [s] of table){const p=BigInt(s);let a=1n,b=1n,t=1;
    for(;t<=D;t++){if(a===0n&&b===1n)break;[a,b]=[b,(a+b)%p]}
    check(t<=D&&D%t===0,'factor does not return');
    if(t<D){pieces.push({s,return:t});continue}
    let c=0n;
    if(p<10000n||PROOFS[s]){
     prime(p,certified);const caps=histogramBound(Q,p,phases,12*Q,12,Q,17),mx=Math.max(...caps);
     c=ceil(BigInt(mx)*S,BigInt(Q*Q));pieces.push({s,return:D,prime:true,peaks:caps,charge:String(c)});
    }else{
     for(const [known] of tr.known)check(gcd(p,BigInt(known))===1n,'small factor inside residual');
     const B=BigInt(tr.cutoff),h=count(p,B);c=BigInt(h)*cost(BigInt(Q),B);pieces.push({s,return:D,prime:false,lower:String(B),quota:h,charge:String(c)});
    }
    total+=c;
   }
   rows.push({D,n,sequence,pieces})
  }
  const survive=S-BigInt(old.upper)+BigInt(layer.upper)-total;check(BigInt(q)*survive>4n*S,'shared two-prime bound');
  results.push({q,old_mass:old.upper,old_layer:layer.upper,new_layer:String(total),survive:String(survive),rows});
 }
 const old19=S-BigInt(receipt.other_finite.find(r=>r.q===19).upper);
 check(19n*old19>4n*S&&23n*9n>4n*50n,'remaining odd primes');
 const support=2n**14n*3n**9n*5n**4n*7n**5n;
 return {scale:String(S),verified_nontrivial_prime_certificates:certified.size,results,survival19:String(old19),normalized_joint_divides:String(support)};
}
const receipt=JSON.parse(readFileSync(process.argv[2],'utf8'));console.log(JSON.stringify(run(receipt),null,2));
