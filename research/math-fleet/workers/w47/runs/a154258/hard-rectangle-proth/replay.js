// Exact BigInt replay; no external prime oracle. Run with Node.js.
const seeds=[
  [
    48,
    0,
    370,
    "271491319553405746004755240321720826513021246385504644257668285277580760771725867591844561752067653761911397",
    3,
    62,
    976
  ],
  [
    48,
    1,
    387,
    "1393537738414929711251861331422170115263076680305239499475783993694179831316466495275527963547936215808130937101",
    7,
    4,
    946
  ],
  [
    72,
    0,
    668,
    "1066085118709052328150050315893951436416799425413375378119063036592702621373973589856333068536076842863161759199435598894526027362674222974159288673574648339122864938190839783077558388408764904647683",
    3,
    488,
    2232
  ],
  [
    72,
    1,
    624,
    "11022169208658891122799245907844961993055690978658063675439911294147276630205180436127792516782745531395509954160416374634641253693307090157663812802209168908028485537640121304984969373",
    7,
    103,
    2186
  ]
];
function replay(seeds){
 const A=(ok)=>{if(!ok)throw Error("verification failed")};
 const mod=(a,m)=>(a%m+m)%m;
 function pow(a,b,m){let c=1n;while(b){if(b&1n)c=c*a%m;a=a*a%m;b>>=1n}return c}
 function pair(n){if(n===0)return [0n,1n];let [a,b]=pair(n>>1),c=a*(2n*b-a),d=a*a+b*b;return n&1?[d,c+d]:[c,d]}
 const f=n=>pair(n)[0];
 const primes=[];for(let p=3;p<20000;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break}if(ok)primes.push(p)}
 const records=[],logs=[];
 for(const [K,parity,k,bs,base,trial,shift_count] of seeds){
   const s0=parity?2:3,t0=K+1,w=f(s0)+f(t0)**2n;
   let shifts=new Set(),ordered=0;for(let s=2;s<=K;s++)for(let t=2;t<=K;t++){let x=f(s),y=f(t),v=x+y*y;if((x%2n||y%2n)&&Number(v%2n)===1-parity){shifts.add(v);ordered++}}
   A(shifts.size===shift_count);A([...shifts].every(x=>x<w));let un=new Set(shifts),a=0n,M=1n,cover=[];
   for(const p of primes){let q=BigInt(p),counts=new Map();for(const x of un){let c=x%q;if(c!==w%q)counts.set(c,(counts.get(c)||0)+1)}if(!counts.size)continue;
      let [r,h]=[...counts.entries()].sort((x,y)=>y[1]-x[1]||Number(x[0]-y[0]))[0];for(const x of un)if(x%q===r)un.delete(x);
      a+=M*mod((r-a)*pow(M%q,q-2n,q),q);M*=q;cover.push([p,Number(r),h]);if(!un.size)break}
   A(!un.size);let b=BigInt(bs),P=1n+(b<<BigInt(k)),n=w+P;
   A(b%2n===1n&&b>0n&&b<(1n<<BigInt(k)));A(pow(BigInt(base),(P-1n)/2n,P)===P-1n);
   A(Number(n%2n)===parity&&n%M===a);A(cover.every(([p,r])=>n%BigInt(p)===BigInt(r)&&w%BigInt(p)!==BigInt(r)));
   for(const x of shifts){let z=n-x;A(cover.some(([p])=>z>BigInt(p)&&z%BigInt(p)===0n))}
   A(k===M.toString(2).length+20);A(b-2n*M*BigInt(trial)>0n&&b-2n*M*BigInt(trial)<2n*M);
   records.push({K,parity,s0,t0,shift_count,cover,M:String(M),a:String(a),k,b:String(b),P:String(P),n:String(n),base,trial});
   logs.push({K,parity,least_max_index:K+1,ordered_rejections:ordered,distinct:shifts.size,prime_bits:P.toString(2).length,cover_primes:cover.length,input_digits:String(n).length,verdict:"PASS"});
 }
 return {records,logs};
}
const result=replay(seeds);
console.log(JSON.stringify(result.records,null,2));
console.error(JSON.stringify(result.logs,null,2));
