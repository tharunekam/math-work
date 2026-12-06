const raw={"2":"2,3,1,3,3,4,2,5,4,6,3,7,4,7,3,5,4,7,4,8,4,10,6,12,8,12,4,8,5,10,6,11,7,14,8,15,6,12,8,15,10,19,10,20,8,17,11,21,12,22,13,25,14,27,18,35","3":"15,29,20,38,23,43,27,52,34,66,37,70,24,46,27,51,32,63,41,79,44,84,35,68,43,83,54,104,58,111,48,93,60,116,65,124,73,141,79,151,99,190,39,76,44,85,53,102,68,129,72,138,58,111,71,135,90,170,95,182,79,151,100,190,106,203,120,231,129,247,163,312,69,133,84,161,106,203,113,217,94,180,119,228,127,243,144,276,154,295,194,372,124,238,156,300,167,320,190,364,203,389,256,492,213,409,227,436,287,550,348,667","4":"228,437,256,490,310,594,391,749,418,801,337,646,409,784,516,989,551,1057,458,878,578,1107,617,1184,701,1344,749,1436,945,1812,402,770,487,935,615,1179,657,1260,546,1048,689,1321,736,1411,836,1602,893,1712,1127,2161,720,1382,909,1743,972,1863,1102,2115,1179,2260,1486,2852,1235,2370,1320,2532,1665,3196,2020,3878,658,1262,798,1531,1007,1931,1076,2064,894,1715,1128,2164,1205,2312,1369,2626,1462,2806,1845,3541,1180,2264,1488,2856,1591,3052,1806,3466,1930,3704,2434,4675,2023,3883,2162,4150,2727,5236,3308,6354,1407,2700,1774,3406,1897,3640,2153,4133,2301,4417,2902,5574,2411,4630,2577,4949,3251,6244,3944,7577,3182,6112,3401,6533,4291,8242,5205,10001,5830,11203","5":"12903,15537,19367,20653,17298,21619,23036,25968,27691,34596,22569,28155,30039,33882,36109,45182,37774,40290,50328,60740,26662,33323,35500,40122,42815,53449,44774,47679,59715,71810,58463,62313,77893,93824,104687,42814,53443,57017,64405,68624,86000,71793,76590,95793,115641,93814,100028,125284,151010,168679,111255,118735,148425,178978,199711,261272"};
const fifth="4467,8436,5377,10160,6698,12669,7142,13511,5981,11317,7476,14143,7959,15077,8970,16998,9566,18125,11939,22657,7795,14774,9727,18428,10378,19661,11693,22189,12461,23648,15578,29604,13036,24738,13905,26385,17354,32974,20931,39809,9209,17453,11502,21821,12252,23248,13845,26277,14774,28041,18429,35020,15439,29335,16440,31239,20591,39124,24742,47068,20159,38304,21469,40844,26835,51058,32300,61524,36037,68650,14773,28041,18429,35014,19658,37359,22187,42218,23643,44981,29605,56395,24735,47058,26390,50200,32978,62815,39809,75832,32294,61520,34437,65591,43099,82185,51946,99064,57981,110698,38303,72952,40846,77889,51056,97369,61523,117455,68651,131060,89748,171524";
function replay(raw,fifth) {
 const V=[7,11,13,17,19,23,29,31], n=8;
 function check(x,msg){if(!x)throw Error(msg)}
 const pc=m=>{let n=0;for(let x=BigInt(m);x;x&=x-1n)n++;return n};
 const S=(U,k)=>{let a=[];for(let s=U;s;s=(s-1)&U)if(pc(s)===k)a.push(s);return a};
 const list=m=>V.filter((q,i)=>m>>i&1);
 const all=k=>Array.from({length:256},(_,i)=>i).filter(i=>pc(i)===k).sort((a,b)=>{let x=list(a),y=list(b);for(let i=0;i<k;i++)if(x[i]!==y[i])return x[i]-y[i];return 0});
 const R={};for(let k=2;k<=5;k++){let m=all(k),a=(k===5?fifth:raw[k]).split(",").map(BigInt);check(a.length===2*m.length,"rank table");m.forEach((s,i)=>R[s]=[a[2*i],a[2*i+1]])}
 check(raw[5].split(",").every((x,i)=>BigInt(x)===R[all(5)[i]][0]+R[all(5)[i]][1]),"fifth splits");
 const factors=n=>{let f=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){if(n%p===0n){f.push(p);while(n%p===0n)n/=p}}if(n>1n)f.push(n);return f};
 const luc=n=>{let a=2n,b=1n;for(let i=0;i<n;i++)[a,b]=[b,a+b];return a};
 const crt=(base,q,d)=>{for(let i=base;i<6*q;i+=6)if(i%q===d)return i;throw Error("CRT")};
 const losses=[], audits=[];let incidences=0;
 for(const tbase of [0,2]){
  let ell=[];
  for(const q of V){
   let L=luc(q),P=[...new Set([...factors(L),...factors(L*L+3n)].filter(x=>x!==2n))], groups=[],H=0;
   for(const p of P){
    let a=0n,b=1n,f=[];for(let i=0;i<=6*q+1;i++){f.push(a);[a,b]=[b,(a+b)%p]}
    let period=0;for(let i=1;i<=6*q;i++)if(f[i]===0n&&f[i+1]===1n){period=i;break}
    check(period===2*q||period===6*q,"singleton period");
    let counts=new Map();
    for(let j=0;j<q;j++){let t=f[crt(tbase,q,j)]**2n;for(let sb of [2,4])for(let i=0;i<q;i++){let v=(f[crt(sb,q,i)]+t)%p;if(!counts.has(v))counts.set(v,Array(q).fill(0));counts.get(v)[j]++;incidences++}}
    let rows=[...new Map([...counts.values()].map(v=>[v.join(","),v])).values()];
    check(rows.every(v=>v.every(x=>x<=2)),"at most one per base");
    let mass=v=>v.reduce((a,b)=>a+b,0);rows.sort((a,b)=>mass(b)-mass(a));H+=mass(rows[0]);
    // Coordinatewise domination is valid for existence of an everywhere-large sum.
    groups.push(rows.filter((v,i)=>!rows.slice(0,i).some(w=>v.every((x,j)=>x<=w[j]))));
   }
   groups.sort((a,b)=>a.length-b.length);
   let tests=[];
   function possible(k){
    let nodes=0,memo=new Map();
    function rec(i,need){
     nodes++;let mass=need.reduce((a,b)=>a+b,0);if(!mass)return true;if(i===groups.length)return false;
     let key=i+":"+need.join(",");if(memo.has(key))return memo.get(key);
     let upper=groups.slice(i).reduce((a,G)=>a+Math.max(...G.map(v=>v.reduce((z,x,j)=>z+Math.min(x,need[j]),0))),0);
     if(upper<mass)return false;
     for(let j=0;j<q;j++)if(need[j]>groups.slice(i).reduce((a,G)=>a+Math.max(...G.map(v=>v[j])),0))return false;
     let next=[...new Map(groups[i].map(v=>{let u=need.map((x,j)=>Math.max(0,x-v[j]));return [u.join(","),u]})).values()];
     next.sort((a,b)=>a.reduce((x,y)=>x+y,0)-b.reduce((x,y)=>x+y,0));
     let ans=next.some(v=>rec(i+1,v));memo.set(key,ans);return ans;
    }
    let ans=rec(0,Array(q).fill(k));tests.push({threshold:k,nodes,possible:ans});return ans;
   }
   let e=Math.floor(H/q);while(e&&!possible(e))e--;ell.push(e);audits.push({tbase,q,prime_count:P.length,primes:P.map(String),H,loss:e,tests});
  }
  check(ell.join(",")===(tbase===0?"1,0,1,0,1,1,1,0":"1,0,1,0,0,0,1,0"),"loss vector");
  losses.push(ell);
 }
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a, fmt=([a,b])=>`${a/gcd(a,b)}/${b/gcd(a,b)}`, lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
 const result={rank_source:"56c26286ad95c4374c92eee69479cdb2ac33562c",quintuple_raw_sha256:"11bf8105d68bae766591b4eba605216a5f97da9eeef2bf96b4c7aaa3955cb229",incidences,audits,parities:[]};
 for(let parity=0;parity<2;parity++){
  const E=losses[parity],prod=(A,U)=>V.reduce((a,q,i)=>U>>i&1?a*BigInt(A[i]):a,1n);
  let small=null;
  for(let k=0;k<5;k++)for(const U of all(k)){let A=V.map((q,i)=>q-E[i]),N=prod(A,U),cost=0n;for(let j=2;j<=k;j++)for(const S0 of S(U,j)){cost+=(R[S0][0]+R[S0][1])*prod(A,U^S0)}let v=[N-cost,N];check(v[0]>0n,"small component");if(!small||lt(v,small.v))small={v,U}}
  let rows=[],count=0;for(const U of all(5)){let active=V.map((q,i)=>i).filter(i=>(U>>i&1)&&E[i]);let groups=[];for(let k=2;k<=5;k++)groups.push(...S(U,k));let worst=null,lim=null;
   for(let m=0;m<(1<<active.length);m++){let A=V.slice(),B=V.slice();active.forEach((i,j)=>((m>>j&1)?A:B)[i]--);let N=prod(A,U)+prod(B,U),cost=0n;for(const T of groups){let x=prod(A,U^T),y=prod(B,U^T);cost+=R[T][0]*(x+y)+R[T][1]*(x>y?x:y)}let v=[N-cost,N];count++;check(v[0]>0n,"full five component");if(!worst||lt(v,worst)){worst=v;lim=m}}
   rows.push({U:list(U),fraction:fmt(worst),numerator:worst[0].toString(),denominator:worst[1].toString(),loss_assignment:lim});
  }
  let min=rows.reduce((a,b)=>lt([BigInt(b.numerator),BigInt(b.denominator)],[BigInt(a.numerator),BigInt(a.denominator)])?b:a);
  check(min.fraction===(parity===0?"76834/1951579":"115807/1820105"),"expected minimum");
  result.parities.push({parity:parity===0?"even":"odd",tbase:parity===0?0:2,loss:E,allocations:count,minimum:min,small:{U:list(small.U),fraction:fmt(small.v)},rows});
 }
 return result;
}
console.log(JSON.stringify(replay(raw,fifth),null,2));
