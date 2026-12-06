// Rank inputs copied from immutable prior shared-square replay blob 4ef578c3cafb3d1bf976e23aed94830d2d0a29ae.
const raw={"2":"2,3,1,3,3,4,2,5,4,6,3,7,4,7,3,5,4,7,4,8,4,10,6,12,8,12,4,8,5,10,6,11,7,14,8,15,6,12,8,15,10,19,10,20,8,17,11,21,12,22,13,25,14,27,18,35","3":"15,29,20,38,23,43,27,52,34,66,37,70,24,46,27,51,32,63,41,79,44,84,35,68,43,83,54,104,58,111,48,93,60,116,65,124,73,141,79,151,99,190,39,76,44,85,53,102,68,129,72,138,58,111,71,135,90,170,95,182,79,151,100,190,106,203,120,231,129,247,163,312,69,133,84,161,106,203,113,217,94,180,119,228,127,243,144,276,154,295,194,372,124,238,156,300,167,320,190,364,203,389,256,492,213,409,227,436,287,550,348,667","4":"228,437,256,490,310,594,391,749,418,801,337,646,409,784,516,989,551,1057,458,878,578,1107,617,1184,701,1344,749,1436,945,1812,402,770,487,935,615,1179,657,1260,546,1048,689,1321,736,1411,836,1602,893,1712,1127,2161,720,1382,909,1743,972,1863,1102,2115,1179,2260,1486,2852,1235,2370,1320,2532,1665,3196,2020,3878,658,1262,798,1531,1007,1931,1076,2064,894,1715,1128,2164,1205,2312,1369,2626,1462,2806,1845,3541,1180,2264,1488,2856,1591,3052,1806,3466,1930,3704,2434,4675,2023,3883,2162,4150,2727,5236,3308,6354,1407,2700,1774,3406,1897,3640,2153,4133,2301,4417,2902,5574,2411,4630,2577,4949,3251,6244,3944,7577,3182,6112,3401,6533,4291,8242,5205,10001,5830,11203","5":"12903,15537,19367,20653,17298,21619,23036,25968,27691,34596,22569,28155,30039,33882,36109,45182,37774,40290,50328,60740,26662,33323,35500,40122,42815,53449,44774,47679,59715,71810,58463,62313,77893,93824,104687,42814,53443,57017,64405,68624,86000,71793,76590,95793,115641,93814,100028,125284,151010,168679,111255,118735,148425,178978,199711,261272"};
const fifth="4467,8436,5377,10160,6698,12669,7142,13511,5981,11317,7476,14143,7959,15077,8970,16998,9566,18125,11939,22657,7795,14774,9727,18428,10378,19661,11693,22189,12461,23648,15578,29604,13036,24738,13905,26385,17354,32974,20931,39809,9209,17453,11502,21821,12252,23248,13845,26277,14774,28041,18429,35020,15439,29335,16440,31239,20591,39124,24742,47068,20159,38304,21469,40844,26835,51058,32300,61524,36037,68650,14773,28041,18429,35014,19658,37359,22187,42218,23643,44981,29605,56395,24735,47058,26390,50200,32978,62815,39809,75832,32294,61520,34437,65591,43099,82185,51946,99064,57981,110698,38303,72952,40846,77889,51056,97369,61523,117455,68651,131060,89748,171524";
function replay(raw,fifth){
 const V=[7,11,13,17,19,23,29,31],pc=x=>{let n=0;while(x){x&=x-1;n++}return n},list=m=>V.filter((q,i)=>m>>i&1),all=k=>Array.from({length:256},(_,i)=>i).filter(i=>pc(i)===k).sort((a,b)=>{let x=list(a),y=list(b);for(let i=0;i<k;i++)if(x[i]!==y[i])return x[i]-y[i];return 0}),R={};
 function check(x,m){if(!x)throw Error(m)}
 for(let k=2;k<=5;k++){let a=(k===5?fifth:raw[k]).split(",").map(BigInt);check(a.length===2*all(k).length,"rank length");all(k).forEach((s,i)=>R[s]=[a[2*i],a[2*i+1]])}
 check(raw[5].split(",").every((x,i)=>BigInt(x)===R[all(5)[i]][0]+R[all(5)[i]][1]),"rank split");
 // If k distinct prime factors of N are all 1 mod h, their product
 // is at least product_{i=1}^k(hi+1). Bound its binary log from below
 // by the sum of floor(log2(hi+1)), computed in exact buckets.
 function cap(h,B){let sum=0n,n=0n;for(let k=1n;;k++){let hi=((1n<<(k+1n))-2n)/h,lo=((1n<<k)-1n+h-1n)/h;if(lo<1n)lo=1n;let count=hi>=lo?hi-lo+1n:0n;if(sum+k*count>B)return n+(B-sum)/k;sum+=k*count;n+=count;}}
 const ranks=[];
 for(let u of all(6)){let v=list(u).map(BigInt),d=v.reduce((a,b)=>a*b,1n),phi=v.reduce((a,b)=>a*(b-1n),1n);R[u]=[cap(2n*d,(7n*phi+640n)/10n),cap(6n*d,(14n*phi+1280n)/10n)];ranks.push({U:list(u),D:String(d),phi:String(phi),caps:R[u].map(String)})}
 const prod=(a,u)=>a.reduce((p,q,i)=>u>>i&1?p*BigInt(q):p,1n),subs=(U,k)=>{let a=[];for(let s=U;s;s=(s-1)&U)if(pc(s)===k)a.push(s);return a};
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,fmt=(n,d)=>`${n/gcd(n,d)}/${d/gcd(n,d)}`,lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
 let results=[];
 for(let E of [[1,0,1,0,1,1,1,0],[1,0,1,0,0,0,1,0]]){
  let rows=[],total=0,overall=null,globalK=42;
  for(let U of all(6)){
   let act=V.map((q,i)=>i).filter(i=>(U>>i&1)&&E[i]),pairs=subs(U,2),high=[];for(let k=3;k<=6;k++)high.push(...subs(U,k));
   let match=[];
   function make(M,g){if(!M){match.push(g);return}let bit=M&-M;for(let p of subs(M,2))if(p&bit)make(M^p,[...g,p])}
   make(U,[]);check(match.length===15,"perfect matchings");
   let mm=match.map(g=>g.reduce((z,p)=>z|1<<pairs.indexOf(p),0)),fact=[];
   function fac(left,chosen){if(!left){fact.push(chosen);return}let b=left&-left;mm.forEach((m,i)=>{if((m&b)&&((m&left)===m))fac(left^m,[...chosen,i])})}
   fac((1<<15)-1,[]);check(fact.length===6,"factorizations");
   let worstK=42,margin=null,lim=null,plainK=42,fullWorst=null;
   for(let m=0;m<1<<act.length;m++){total++;let A=V.slice(),B=V.slice();act.forEach((i,j)=>((m>>j&1)?A:B)[i]--);let NA=prod(A,U),NB=prod(B,U),N=NA+NB;
    const single=T=>{let x=prod(A,U^T),y=prod(B,U^T);return R[T][0]*(x+y)+R[T][1]*(x>y?x:y)};
    // Independent disjoint pairs: exact union on each phase, maximum
    // over all allocations of the 6D counts (multiaffine, endpoints).
    let costs=match.map(g=>{let z=0n;for(let mask=0;mask<8;mask++){let ca=1n,cb=1n;g.forEach((p,i)=>{let [r,s]=R[p],a=prod(A,p),b=prod(B,p);check(r+s<=a&&r+s<=b,"pair capacity");ca*=a-r-((mask>>i&1)?s:0n);cb*=b-r-((mask>>i&1)?0n:s)});let c=N-ca-cb;if(c>z)z=c}return z});
    let base=fact.map(f=>f.reduce((a,i)=>a+costs[i],0n)).reduce((a,b)=>a<b?a:b);
    let plain=pairs.reduce((a,b)=>a+single(b),0n);check(base<=plain,"matching improvement");
    let H=high.map(single).sort((a,b)=>a>b?-1:a<b?1:0);let pref=[0n];for(let h of H)pref.push(pref.at(-1)+h);
    let k=0,j=0;while(k<H.length&&base+pref[k+1]<N)k++;while(j<H.length&&plain+pref[j+1]<N)j++;worstK=Math.min(worstK,k);plainK=Math.min(plainK,j);
    if(!fullWorst||lt([N-base-pref.at(-1),N],fullWorst))fullWorst=[N-base-pref.at(-1),N];
    // record all per-allocation bounds so independent consumer can choose k
    let v=[N-base-pref[10],N];if(!margin||lt(v,margin)){margin=v;lim=m;}
   }
   globalK=Math.min(globalK,worstK);if(!overall||lt(margin,overall))overall=margin;
   rows.push({U:list(U),minHigher:worstK,plainHigher:plainK,tenMargin:fmt(...margin),tenLim:lim,allHigherMargin:fmt(...fullWorst)});
  }
  results.push({loss:E,allocations:total,globalK,tenMinimum:fmt(...overall),rows});
 }
 return {ranks,results};
}
console.log(JSON.stringify(replay(raw,fifth),null,2));
