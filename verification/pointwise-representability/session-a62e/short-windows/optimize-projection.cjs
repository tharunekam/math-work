/*
 * Short translated windows, sess-20261210-0100-a62e. Run with:
 *    node optimize-projection.cjs
 * This is an exhaustive integer audit of a specific union bound. It is
 * neither a Lean proof nor an optimality claim for other sieving methods.
 * Original sieve by sess-20261208-1450-91c7b2. The rows, counted with
 * multiplicity, are from SunPeelingCertificateA639, Git blob
 * 31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f.
 */
"use strict";
function optimize() {
  const rows = [[7,3],[11,5],[19,9],[23,11],[31,15],[43,21],[47,23],[59,29],[67,11],[71,35],[79,39],[83,41],[103,17],[107,53],[127,63],[131,65],[139,69],[151,25],[163,81],[167,83],[179,89],[191,95],[199,99],[211,105],[223,111],[227,113],[239,119],[251,125],[263,131],[271,15],[283,141],[307,17],[311,155],[331,165],[347,173],[359,179],[367,61],[379,189],[383,191],[419,209],[431,43],[439,73],[443,221],[463,231],[467,233],[479,239],[487,243],[491,49],[499,83],[503,251],[523,29],[547,7],[563,281],[571,285],[587,293],[599,299],[607,303],[619,103],[631,315],[643,107],[647,323],[659,329],[683,31],[691,345],[719,359],[727,121],[739,369],[743,371],[751,375],[787,131],[811,405],[823,411],[827,413],[839,419],[859,429],[863,431],[883,63],[887,443],[907,453],[911,455],[919,153],[947,473],[967,161],[971,485],[983,491],[991,165],[1019,509],[1031,515],[1039,519],[1051,105],[1063,531],[1087,543],[1091,109],[1103,551],[1123,561],[1151,575],[1163,581],[1171,117],[1187,593],[1223,47],[1231,615],[1259,629],[1279,639],[1283,641],[1291,645],[1303,217],[1307,653],[1319,659],[1327,663],[1367,683],[1399,233],[1423,711],[1427,713],[1439,719],[1447,723],[1451,725],[1459,729],[1471,147],[1483,741],[1487,743],[1499,749],[1511,151],[1523,761],[1531,85],[1543,257],[1559,779],[1567,783],[1571,785],[1579,789],[1583,113],[1607,803],[1619,809],[1627,813],[1663,831],[1667,833],[1699,849],[1723,861],[1747,873],[1759,293],[1783,297],[1787,893],[1811,905],[1823,911],[1831,915],[1847,923],[1867,311],[1871,17],[1879,313],[1907,953],[1931,965],[1951,975],[1979,989],[1987,993],[1999,999],[2003,1001],[2011,1005],[2027,1013],[2039,1019],[2063,1031],[2083,1041],[2087,1043],[2099,1049],[2111,211],[2131,71],[2143,1071],[2179,121],[2203,367],[2207,1103],[2239,1119],[2243,1121],[2251,125],[2267,1133],[2287,381],[2311,1155],[2339,1169],[2347,1173],[2351,1175],[2371,1185],[2383,397],[2399,1199],[2411,1205],[2423,1211],[2447,1223],[2459,1229],[2467,1233],[2503,1251],[2531,1265],[2539,1269],[2543,1271],[2551,75],[2579,1289],[2591,259],[2647,1323],[2659,1329],[2663,1331],[2671,445],[2683,1341],[2687,1343],[2699,1349],[2707,1353],[2711,1355],[2719,1359],[2731,1365],[2767,1383],[2791,279],[2803,467],[2819,1409],[2843,203],[2851,19],[2879,1439],[2887,39],[2903,1451],[2927,209],[2939,1469],[2963,1481],[2971,495],[2999,1499],[3011,1505],[3019,503],[3023,1511],[3067,511],[3079,57],[3083,1541],[3119,1559],[3163,1581],[3167,1583],[3187,59],[3191,319],[3203,1601],[3251,1625],[3259,1629],[3271,1635],[3299,1649],[3307,1653],[3319,553],[3323,1661],[3331,1665],[3343,557],[3347,1673],[3359,1679],[3371,1685],[3391,1695],[3407,1703],[3463,1731],[3467,1733],[3491,1745],[3499,583],[3511,135],[3527,1763],[3539,1769],[3547,1773],[3559,1779],[3571,1785],[3583,1791],[3607,601],[3623,1811],[3631,605],[3643,1821],[3659,1829],[3671,1835],[3691,369],[3719,1859],[3727,1863],[3739,623],[3767,1883],[3779,1889],[3803,1901],[3823,1911],[3847,641],[3851,11],[3863,1931],[3907,651],[3911,1955],[3919,1959],[3923,1961],[3931,1965],[3943,1971],[3947,1973],[3967,661],[4003,2001],[4007,2003],[4019,49],[4027,2013],[4051,405],[4079,2039],[4091,2045],[4099,683],[4111,411],[4127,2063],[4139,2069],[4159,2079],[4211,2105],[4219,2109],[4231,2115],[4243,2121],[4259,2129],[4271,2135],[4283,2141],[4327,2163],[4339,241],[4363,2181],[4391,2195],[4423,2211],[4447,2223],[4451,2225],[4463,2231],[4483,747],[4507,2253],[4519,2259],[4523,2261],[4547,2273],[4567,2283],[4583,2291],[4591,135],[4603,2301],[4639,2319],[4643,2321],[4651,2325],[4663,2331],[4679,2339],[4691,2345],[4703,2351],[4723,2361],[4751,2375],[4759,2379],[4783,797],[4787,2393],[4799,2399],[4831,2415],[4871,2435],[4903,2451],[4919,2459],[4931,2465],[4943,2471],[4951,165],[4967,2483],[4987,2493],[4999,2499],[5003,2501],[5011,835],[5023,2511],[5039,2519],[5051,2525],[5059,843],[5087,2543],[5099,2549],[5107,69],[5119,2559],[5147,2573],[5167,369],[5171,235],[5179,863],[5227,871],[5231,2615],[5279,2639],[5303,2651],[5323,887],[5347,2673],[5351,535],[5387,2693],[5399,2699],[5407,2703],[5419,2709],[5431,2715],[5443,2721],[5471,2735],[5479,2739],[5483,2741],[5503,2751],[5507,2753],[5519,2759],[5527,921],[5531,395],[5563,2781],[5591,559],[5623,937],[5639,2819],[5647,2823],[5651,2825],[5659,943],[5683,2841],[5711,2855],[5743,261],[5779,2889],[5783,2891],[5791,965],[5807,2903],[5827,2913],[5839,973],[5843,127],[5851,975],[5867,2933],[5879,2939],[5903,2951],[5923,2961],[5927,2963],[5939,2969],[5987,2993],[6007,3003],[6011,601],[6043,1007],[6047,3023],[6067,337],[6079,1013],[6091,29],[6131,3065],[6143,3071],[6151,3075],[6163,3081],[6199,3099],[6203,3101],[6211,115],[6247,347],[6263,3131],[6271,1045],[6287,3143],[6299,3149],[6311,631],[6323,3161],[6343,3171],[6359,187],[6367,3183],[6379,3189],[6427,3213],[6451,3225],[6491,3245],[6547,3273],[6551,3275],[6563,193],[6571,3285],[6599,3299],[6607,3303],[6619,3309],[6659,3329],[6679,477],[6691,3345],[6703,1117],[6719,3359],[6763,3381],[6779,3389],[6791,3395],[6803,3401],[6823,3411],[6827,3413],[6863,3431],[6871,3435],[6883,31],[6899,3449],[6907,3453],[6911,3455],[6947,3473],[6959,3479],[6967,1161],[6971,205],[6983,3491],[6991,233],[7019,3509],[7027,1171],[7039,3519],[7043,503],[7079,3539],[7103,3551],[7127,509],[7151,3575],[7159,3579],[7187,3593],[7207,3603],[7211,3605],[7219,1203],[7243,3621],[7247,3623],[7283,3641],[7307,3653],[7331,733],[7351,1225],[7411,3705],[7451,149],[7459,3729],[7487,3743],[7499,3749],[7507,417],[7523,3761],[7547,3773],[7559,3779],[7583,3791],[7591,253],[7603,3801],[7607,3803],[7639,1273],[7643,3821],[7687,427],[7691,3845],[7699,3849],[7703,3851],[7723,3861],[7727,3863],[7759,3879],[7823,3911],[7867,3933],[7879,3939],[7883,3941],[7907,3953],[7919,3959],[7927,3963],[7951,1325],[7963,1327],[8011,1335],[8039,4019],[8059,4029],[8087,4043],[8111,4055],[8123,4061],[8147,4073],[8167,4083],[8171,4085],[8179,4089],[8191,455],[8219,4109],[8231,4115],[8243,4121],[8263,4131],[8287,4143],[8291,4145],[8311,4155],[8363,4181],[8387,4193],[8419,4209],[8423,4211],[8431,4215],[8443,4221],[8447,4223],[8467,4233],[8527,1421],[8539,4269],[8543,4271],[8563,4281],[8599,4299],[8623,4311],[8627,4313],[8647,4323],[8663,4331],[8699,4349],[8707,1451],[8719,4359],[8731,4365],[8747,4373],[8779,209],[8783,4391],[8803,1467],[8807,4403],[8819,4409],[8831,883],[8839,4419],[8863,4431],[8867,4433],[8887,4443],[8923,4461],[8951,25],[8963,4481],[8971,4485],[8999,4499],[9007,4503],[9011,901],[9043,4521],[9059,647],[9067,4533],[9091,4545],[9103,1517],[9127,4563],[9151,4575],[9187,4593],[9199,4599],[9203,4601],[9227,4613],[9239,4619]];
  const M = 1043568702275174901969771680700965075118593392386724675135658122645202900710876363726638983895329859457157915927497709124328625618788627568252066339219127125075959239966376656961707566756175581896139115193542235941446243191569566519355879910190513772908941055342017807117975221538745492484674239383378578765495066401181535968832018668314869305616648484781271411363571435617608379505681180220046117606895395045634482457040287873456263440409646260323276523214952101551486651191458617519476600623693871708285681198635496517159217380602226689110198099772868221456121617276476554259102245799713745912483313332215225795811430958904624093861373757375n;
  const N0 = 539782770694474748010010619662540153919947125n;
  const targetN = N0/97n*103n, targetL=5502n, B=targetN*targetL;
  const fail=(test,label)=>{if(!test)throw Error(label);};
  const gcd=(a,b)=>{while (b) [a,b]=[b,a%b]; return a;};
  const str=x=>x.toString();
  const ms=rows.map(x=>x[1]);
  let prod=1n, primeCount=0;
  for(let p=7;p<=9239;p+=4){
    let prime=true;
    for(let d=3;d*d<=p;d+=2)if(p%d===0){prime=false;break;}
    if(!prime)continue;
    let v=1,m=0;
    do {v=v*9%p;m++;} while (v!==1 && m<p);
    const [p0,m0]=rows[primeCount++];
    fail(p===p0 && m===m0 && v===1,"row");
    prod=prod/gcd(prod,BigInt(m))*BigInt(m);
  }
  fail(primeCount===575 && rows.length===575 && prod===M,"order and lcm census");
  const small=[3,5,7,11,13], maxima=[6,3,3,3,2];
  let U=M;
  for(let i=0;i<small.length;i++){
    const a=BigInt(small[i])**BigInt(maxima[i]);
    fail(U%a===0n,"missing small power"); U/=a;
  }
  const ps=[];
  for(let q=17;q<=Math.max(...ms);q+=2){
    if(U%BigInt(q)===0n){
      ps.push(q); U/=BigInt(q);
      fail(U%BigInt(q)!==0n,"unexpected repeated factor");
      for(let r=2;r*r<=q;r++)fail(q%r!==0,"nonprime");
    }
  }
  fail(U===1n && ps.length===223,"factorization of M");
  const parts=ms.map(m=>{
    const big=[];
    for(let j=0;j<ps.length;j++)if(m%ps[j]===0)big.push(j);
    fail(big.length<=2,"more than two large factors");
    return [m,big];
  });
  // For NL<=B, at most 24 prime divisors of N can be >=101.
  // Every such absent prime accounts for a different omitted row,
  // because no order has two such prime divisors.
  const many=ps.filter(x=>x>=101);
  fail(101n**25n>B && 101*101>Math.max(...ms),"count premise");
  for(const p of many)fail(ms.some(m=>m%p===0),"absent prime factor");
  const minL=BigInt(many.length-24+1);
  const maxN=B/minL;
  const allQ=n=>ms.map(m=>BigInt(m)/gcd(n,BigInt(m))).filter(q=>q>1n);
  const cost=(qs,t)=>qs.reduce((a,q)=>a+(t+q-1n)/q,0n);
  // If L is infeasible, all L' in [L,cost(L)] are infeasible too,
  // since cost is monotone. This evaluates the first feasible L exactly.
  function first(qs,limit){
    let l=BigInt(qs.length+1),hops=0;
    for(;l<=limit;){
      let amount=cost(qs,l);
      if(amount<l)return {L:str(l),cost:str(amount),slack:str(l-amount),hops};
      l=amount+1n; hops++;
    }
    return null;
  }
  // Every successful choice has H=sum(1/q for q>1) < 1. At a node
  // n, only primes ps[i:] remain undecided. A row with TWO undecided
  // primes is dropped from the lower bound. One undecided prime gives
  // two possible costs. For fixed rows use their actual costs.
  // Round 1/q DOWN to multiples of 1/S. For weights choose
  // floor(16*log2(p)) via binary length. Any admissible set of
  // selected primes satisfies sum(weights)<=floor(16*log2(maxN/n floor)).
  // No floating point logarithms are used. Relax selection fractionally.
  const S=1000000000n;
  const boundQ=q=>q===1n?0n:S/q;
  const bits=x=>BigInt((x**16n).toString(2).length-1);
  const costs=ps.map(q=>bits(BigInt(q)));
  let exactCandidateChecks=0,smallCases=0,visited=0,pruned=0,unfit=0,leaves=0,massEligible=0;
  let survivingSmall=[],winners=[];
  function prune(n,i){
    let bound=0n,budget=bits(maxN/n);
    const profits=new Array(ps.length).fill(0n);
    for(const [m,big] of parts){
      if(big.length===2 && big[0]>=i)continue;
      const val=BigInt(m),q=val/gcd(n,val);
      bound+=boundQ(q);
      if(big.length && big[big.length-1]>=i){
        const j=big[big.length-1];
        profits[j]+=boundQ(q)-boundQ(q/BigInt(ps[j]));
      }
    }
    const idx=[];
    for(let j=i;j<ps.length;j++)if(profits[j]>0n)idx.push(j);
    idx.sort((a,b)=>{
      const lhs=profits[a]*costs[b],rhs=profits[b]*costs[a];
      return lhs>rhs?-1:lhs<rhs?1:a-b;
    });
    for(const j of idx){
      if(budget<costs[j])return (bound-S)*costs[j]>=profits[j]*budget;
      budget-=costs[j]; bound-=profits[j];
    }
    return bound>=S;
  }
  function visit(n,i){
    visited++;
    if(n>maxN){unfit++;return;}
    if(prune(n,i)){pruned++;return;}
    if(i===0)survivingSmall.push(str(n));
    if(i<ps.length && BigInt(ps[i])*n<=maxN) {
      visit(n,i+1);visit(n*BigInt(ps[i]),i+1);return;
    }
    leaves++;
    const qs=allQ(n), numerator=qs.reduce((a,q)=>a+M/q,0n);
    if(numerator>=M)return;
    massEligible++;
    const r=first(qs,B/n);
    exactCandidateChecks++;
    if(r)winners.push({N:str(n),...r,NL:str(n*BigInt(r.L))});
  }
  function enumerate(n,i){
    if(i===small.length){smallCases++;visit(n,0);return;}
    for(let k=0;k<=maxima[i];k++){enumerate(n,i+1);n*=BigInt(small[i]);}
  }
  enumerate(1n,0);
  fail(smallCases===1344,"small census");
  fail(winners.length===1 && winners[0].N===str(targetN) &&
    winners[0].L===str(targetL),"unique optimum");
  // Separate, exhaustive short scan at the winning N to check the
  // jumping search and the strict inequality at equality cases.
  const qs=allQ(targetN),histogram={};
  for(const q of qs)histogram[str(q)]=(histogram[str(q)]||0)+1;
  const groups=Object.entries(histogram).map(([q,k])=>[BigInt(q),BigInt(k)]);
  let previousBest=null,previousArg=null;
  for(let l=1n;l<targetL;l++){
    const z=groups.reduce((a,[q,k])=>a+k*((l+q-1n)/q),0n)-l;
    fail(z>=0n,"earlier feasible L");
    if(previousBest===null || z<previousBest){previousBest=z;previousArg=l;}
  }
  const factors=small.map((p,i)=>[p,maxima[i]]);
  for(const p of ps)if(targetN%BigInt(p)===0n)factors.push([p,1]);
  fail(factors.reduce((a,[p,e])=>a*BigInt(p)**BigInt(e),1n)===targetN,"factors");
  fail(M%targetN===0n && cost(qs,targetL)===5501n,"final budget");
  const base=first(allQ(N0),20000n);
  return {
    status:"PASS exhaustive integer optimization of the ceiling-sum projection bound only",
    session:"sess-20261210-0100-a62e",certificate_blob:"31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f",
    limits:"No Lean verdict. Does not rule out improvements using information beyond the projected ceiling sum.",
    rows:ms.length,full_lcm:M.toString(),large_primes:ps.length,orders_with_two_large_factors:parts.filter(([_,a])=>a.length===2).length,
    primes_at_least_101:many.length,minimum_L_for_NL_at_most_B:str(minL),max_N_for_search:str(maxN),
    baseline:{N:str(N0),...base,NL:str(N0*BigInt(base.L))},
    smallCases,survivingSmall,visited,unfit,pruned,leaves,massEligible,exactCandidateChecks,
    rounding_denominator:str(S),weight_scale:16,upper_bound_B:str(B),winners,factors,
    covered_orders:ms.length-qs.length,tail_orders:qs.length,tail_histogram:histogram,
    cost_at_L_minus_one:str(cost(qs,targetL-1n)),previous_min_cost_minus_L:str(previousBest),first_previous_min_at_L:str(previousArg),
    mass_numerator_over_full_lcm:str(qs.reduce((a,q)=>a+M/q,0n))
  };
}
if(typeof module!=="undefined")module.exports={optimize};
if(typeof require==="function" && typeof module!=="undefined" && require.main===module)
  process.stdout.write(JSON.stringify(optimize(),null,2)+"\n");
