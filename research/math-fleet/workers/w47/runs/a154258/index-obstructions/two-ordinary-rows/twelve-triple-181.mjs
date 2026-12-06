function tripleCertificate(rowIndices,parity,ceiling,budget,cut=401, extra=[]){
 const F=[0n,1n];while(F.length<=Math.max(ceiling,...rowIndices))F.push(F.at(-1)+F.at(-2));
 const shifts=[...new Set(rowIndices.flatMap(s=>F.slice(2,ceiling+1).filter(y=>Number((F[s]+y)%2n)!==parity&&((F[s]|y)&1n)).map(y=>F[s]+y*y)))].sort((a,b)=>a<b?-1:1);
 const bits=shifts.map((_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(shifts.length))-1n;
 const count=x=>{let n=0;while(x){x&=x-1n;n++}return n},gcd=(x,y)=>{while(y){const r=x%y;x=y;y=r}return x};
 const primes=[],groups=[];
 for(let n=2;n<=cut;n++)if(!primes.some(p=>BigInt(n)%p===0n)){
   const p=BigInt(n);primes.push(p);if(n===2)continue;
   const col=new Map();for(let i=0;i<shifts.length;i++){const v=shifts[i]%p;col.set(v,(col.get(v)??0n)|bits[i])}
   const bins=[...col].map(([r,m])=>[String(r),m,count(m)]).filter(z=>z[2]>2);
   if(bins.length)groups.push({q:String(p),bins});
 }
 for(const value of extra){const p=BigInt(value);if(p<=BigInt(cut)||p>1000000n)throw Error('label range');for(let k=2n;k*k<=p;k++)if(p%k===0n)throw Error('composite label');const col=new Map();for(let i=0;i<shifts.length;i++){const r=shifts[i]%p;col.set(r,(col.get(r)??0n)|bits[i])}const bins=[...col].map(([r,m])=>[String(r),m,count(m)]).filter(z=>z[2]>2);if(bins.length)groups.push({q:String(p),bins});}
 const clear=d=>{for(const p of primes)while(d%p===0n)d/=p;return d};
 const differences=shifts.map((h,i)=>shifts.map((j,k)=>i===k?0n:i<k?clear(j-h):0n));
 const wild=new Set();let gcds=0;
 for(let i=0;i<shifts.length;i++){
   const tail=differences[i],candidates=new Set();
   for(let j=i+1;j<shifts.length;j++)if(tail[j]>1n)for(let k=j+1;k<shifts.length;k++)if(tail[k]>1n){const d=gcd(tail[j],tail[k]);if(d>1n)candidates.add(d);}
   for(let d of candidates){gcds++;for(const e of extra){const p=BigInt(e);while(d%p===0n)d/=p;}if(d===1n)continue;let m=bits[i];for(let j=i+1;j<shifts.length;j++)if(gcd(tail[j],d)>1n)m|=bits[j];wild.add(m);}
 }
 const sorted=[...wild].map(m=>[m,count(m)]).sort((a,b)=>b[1]-a[1]),kept=[];
 for(const [m,size] of sorted)if(!kept.some(h=>(m&~h)===0n)){kept.push(m);groups.push({q:"wild",bins:[["",m,size]]})}
  return {shifts:shifts.map(String),groups:groups.map(o=>({q:o.q,bins:o.bins.map(([r,m,size])=>[r,m.toString(16),size])})),gcds};
}
function weightedBranch(data,patterns,roundLimit=60,nodeLimit=20000) {
 const qs=[],N=data.shifts.length,ss=data.shifts.map(BigInt),rr=qs.map(p=>ss.map(n=>Number(n%BigInt(p))));
 function items(h){const out=[];for(let j=0;j<h.length;j++){const a=parseInt(h[h.length-1-j],16);for(let i=0;i<4;i++)if(a&(1<<i))out.push(4*j+i)}return out}
 const gs=data.groups.filter(g=>!qs.includes(Number(g.q))).map(g=>g.bins.map(x=>items(x[1])));
 const rows=[];
 for(const f of patterns){let nodes=0,checks=0;
 function go(A,remain,k){if(++nodes>nodeLimit)return -1;if(A.length<=2*k)return 1;if(!k)return 0;
  const active=new Uint8Array(N);for(const i of A)active[i]=1;
  const groups=[];for(const g of remain){const bins=[];for(const b of g){const m=b.filter(i=>active[i]);if(m.length>2)bins.push(m)}if(bins.length)groups.push(bins)}
  if(!groups.length)return 0;
  const w=new Float64Array(N),v=new Int32Array(N),hits=new Uint8Array(N);for(const i of A)w[i]=1;
  const poss=groups.map(g=>new Uint8Array(g.length+1).fill(1));
  let bestG=0;
  for(let it=0;it<roundLimit;it++){checks++;
   let mx=0;for(const i of A)mx=Math.max(mx,w[i]);let S=0,first=-1,second=-1;
   for(const i of A){v[i]=Math.round(2e5*w[i]/mx);S+=v[i];if(first<0||v[i]>v[first]){second=first;first=i}else if(second<0||v[i]>v[second])second=i}
   const pair=[first,second],pc=v[first]+v[second],top=[],scores=[];
   for(let gi=0;gi<groups.length;gi++){const g=groups[gi];let cap=pc,bi=-1;const z=[];for(let b=0;b<g.length;b++){let c=0;for(const i of g[b])c+=v[i];z.push(c);if(c>cap){cap=c;bi=b}}scores.push(z);if(bi>=0)top.push([cap,gi,bi])}
   top.sort((a,b)=>b[0]-a[0]);const ranks=new Int32Array(groups.length).fill(k+1);
   for(let a=0;a<k&&a<top.length;a++)ranks[top[a][1]]=a;
   let ub=0;hits.fill(0);for(let a=0;a<k;a++){const [c,gi,bi]=top[a]??[pc,-1,-1];ub+=c;for(const i of (gi<0?pair:groups[gi][bi]))hits[i]++}
   if(ub<S)return 0;
   const kth=top[k-1]?.[0]??pc,next=top[k]?.[0]??pc;let min=Infinity,chosenScore=-1e9;bestG=-1;
   for(let gi=0;gi<groups.length;gi++){const z=scores[gi],ok=poss[gi],a=ranks[gi],cost=a<k?top[a][0]:kth;
    const rest=ub-cost;if(a<k&&rest+next<S)ok[z.length]=0;
    let c=ok[z.length];for(let b=0;b<z.length;b++){if(rest+z[b]<S)ok[b]=0;c+=ok[b]}
    if(!c)return 0;
    if(c===1 && ok[z.length])continue;
    const score=(a<k ? (k-a)*10 : 0) + (ok[z.length] ? 0 : 1000) - Math.log(c)*4;
    if(score>chosenScore){min=c;chosenScore=score;bestG=gi}
   }
   const eta=it<12?0.44:it<38?0.23:0.12;
   for(const i of A)w[i]=w[i]/mx*Math.exp(-eta*hits[i]);
  }
  if(bestG<0)return 0;
  const g=groups[bestG],ok=poss[bestG],rest=groups.map((t,i)=>i===bestG?[]:t.filter((b,j)=>poss[i][j])).filter(t=>t.length);
  const options=g.map((b,i)=>[b,i]).filter(([b,i])=>ok[i]).sort((a,b)=>b[0].length-a[0].length);
  for(const [b] of options){const hit=new Uint8Array(N);for(const i of b)hit[i]=1;const sol=go(A.filter(i=>!hit[i]),rest,k-1);if(sol)return sol}
  return ok[g.length]?go(A,rest,k):0;
 }
 const A=Array.from({length:N},(_,i)=>i).filter(i=>f.every((x,h)=>x!==rr[h][i]));
 const result=go(A,gs,12-f.filter(x=>x>=0).length);rows.push({f,result,nodes,checks});}
 return rows;
}
const labels=["1511","751","1499","1427","1291","643","503","1429","1423","431","757","647","1433","1297","1979","659","1973","3739","1867","2447","1223","1319","439","3877","1871","467","661","991","1873","409","613","4523","2087","641","4271","3863","631","773","997","523","4637","1783","3391","1933","673","1831","1597","617","2467","5413","2693","827","911","1543","443","1187","3137","563","1579","1733","70981","4723","463","4091","13421","4441","1109","419","10979","10151","11831","2237","883","7321","709","1019","491","919","487","1061","2203","1531","521","9521","823","2269","449","4339","1373","2633","2549","1097","3529","2213","727","4349","2063","461","1523","797","701","953","809","2027","5711","1013","977","3761","3299","1307","1669","3911","1301","6679","4021","421","16561","2161","743","2089","821","5323","7129","2719","1607","12037","1481","2207","1231","1213","1021","3067","4657","4679","571","733","983","1801","761","16057","28657","719","2657","853","569","3571","6173","677","2477","5197","8237","499","1823","1493","881","557","1399","1951","1031","11239","509","7057","739","7741","30427","9203","6067","433","1049","8849","3623","14879","2113","5743","9349","541","971","2243","1609","1151","8171","619","967","1153","1103","599","1931","6449","1627","2689","11987","9661","188527","907","1613","3001","787","2131","587","3929","2221","1549","7411","2767","457","1993","1877","2069","2503","4481","514229","1249","1327","1439","691","5779","1559","29641","1667","6863","3677","3023","2017","1069","2273","1367","2671","494567","947","1787","1571","6907","3659","2143","577","1489","4547","811","27073","6967","4513","90481","863","2521","1321","479","1637","3457","829","3217","1063","2333","1039","1193","19801","2591","2251","1553","4253","683","4567","1721","3011","937","2399","1117","14503","1471","2393","2029","5333","1811","141961","653","44851","859","1009","19489","9901","1217","1381","18461","1487","1889","1129","2081","2459","2389","1753","4451","1409","1123","11083","1987","941","7873","3631","6857","103681","1459","1087","10613","12071","135721","769","1051","9467","1693","3917","6911","1699","3637","1601","63443","4951","4231","5351","4783","3079","6709","1237","4049","2473","10867","887","3701","857","15271","6091","3691","607","8623","6089","1279","2969","2957","5471","1879","1093","109441","547","6823","1741","1483","3041","3221","4643","1091","6803","1289","5879","8969","4243","3931","1259","1619","593","9829","2137","12421","6311","4937","28909","3607","11317","7211","6871","5059","2179","3329","1303","8863","3967","3187","6007","839","11897","13681","7307","1033","4759","6427","601","6569","4099","10067","2083","2129","14983","10093","5081","12113","18307","570601","1997","28201","474541","81031","1747","4603","8867","1447","877","3191","54833","1657","2971","3593","22619","4903","2879","9377","4373","1453","2351","3167","95419","4507","11621","1621","15413","8431","20353","2423","3767","8219","3251","1283","39161","20641","1583","1277","5279","5107","2687","11701","2791","7193","4591","2347","3823","1567","1999","7727","2749","5503","3253","3037","7351","5501","4153","1163","1901","12889","10139","7027","6673","11243","4229","2939","3359","9421","5791","1229","17749","3121","45439","2617","19403","4327","3361","7297","12893","3491","6373","6151","16253","12377","2797","34543","2677","3673","1913","2837","2647","26449","4639","5477","24571","5641","6607","4831","6779","5857","1171","7187","3733","3331","1697","4799","1789","50123","1201","6733","929","2663","1361","7079","13217","27067","11483","6763","6529","4861","7243","3539","5011","4447","20477","2953","27941","3061","3413","8461","33851","4133","3533","4337","6263","7457","20327","2239","3463","1181","2011","28661","9337","15031","2153","16183","17029","5953","9293","2003","1723","2293","8839","10733","47533","304373","48259","128621","5741","61493","20857","3323","26309","2753","5981","5521","2371","5479","2861","14699","1777","3797","10499","7879","11471","6359","6637","2609","5507","2801","71479","5867","4931","5881","14557","4079","2357","10501","5821","4621","3793","7639","5419","6961","3467","28283","1907","15629","2557","2341","500723","2999","2699","7039","8081","25087","1451","14639","8543","7643","9127","5749","4111","134219","1709","30859","8191","2099","5281","18119","8941","6287","4691","2141","19973","2903","5813","2383","8369","3301","5417","22157","4219","9677","6473","10861","6163","58991","21739","1759","10193","10711","41609","7607","12577","6203","5051","8117","3019","2111","9733","3347","20899","4909","2833","5273","6211","7759","6991","1949","2039","16361","111977","3259","2267","5227","25073","3547","162563","7177","2729","12049","6781","3719","8111","3779","3517","1663","12413","469169","2819","5153","11887","2777","5737","6299","7853","2741","5443","8167","2551","22381","4421","4463","13297","3169","7603","11299","14831","6217","39323","2909","3581","36677","14867","2683","3769","5231","6101","3203","5023","2887","14057","69497","8707","4007","3989","4289","5179","2707","70229","5441","91229","13159","24049","37117","3559","29201","35999","233353","4673","3803","11801","76091","8573","3643","4157","9067","8831","4973","2927","4493","121421","15971","3583","80239","4987","3083","14923","13729","7877","1861","4297","2851","2803","4177","3617","94379","7789","9221","20149","24019","6997","4933","23623","3181","11617","5119","17923","2659","22031","7829","5897","1847","2311","6841","4139","4483","2339","34031","12487","69691","6577","3371","2287","8693"];
const g=tripleCertificate([2,4,5,7],1,181,12,401,labels);
const rows=weightedBranch(g,[[]],40,500000);
if(rows.length!==1||rows[0].result!==0)throw Error('unresolved');
console.log(JSON.stringify({labels:labels.length,shifts:g.shifts.length,tripleGcdCandidates:g.gcds,groups:g.groups.length,rows}));
