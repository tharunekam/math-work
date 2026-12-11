# Exact cheapest deletion and full occupancy-type alteration

W67 lower strand, Erdos712 root remains IN_PROGRESS. Let b_1<=...<=b_s be positive integer parent multiplicities, k=sum b_i, g=k-r. For a deletion vector d with sum g and 0<=d_i<=b_i its physical child/parent word ratio is prod (b_i)_(d_i)/(k)_g (falling factorial). The exact minimum of the numerator is obtained by greedily exhausting smallest fibres in order, then partially deleting the next fibre.

Proof: consider two coordinates a<=b and total deletion l. The feasible first deletion x lies between max(0,l-b) and min(a,l). The product f(x)=(a)_x(b)_(l-x) has consecutive ratio (a-x)/(b-l+x+1), decreasing with x, hence its minimum occurs at an endpoint. The right endpoint is no worse: for l<=a compare (a)_l<= (b)_l; for a<l<=b compare a! (b)_(l-a) <= (b)_l by a! <= (b-l+a)_a; for l>b both endpoints equal a!b!/(a+b-l)!. Thus moving as many deletions as possible to the smaller coordinate never increases cost. Apply to the first coordinate and each later coordinate until it is full or all deletions are there; repeat on the suffix. This proves exact greedy optimality for all k,r, including ties and zero deletions.

For each integer partition b of k into s<=q positive parts, with multiplicity m_j of size j, parent word weight W=(q)_s k!/(prod b_i! prod m_j!). The exact distinct child count N=[x^g]prod S_(b_i)(x), exact minimum repair R from greedy. Independently select every r-occupancy with probability p, repair each uncovered parent at its cheapest child. As in pinned doubleton theorem, expectation/union bound yields d(k,r)>=1-p-sum W R (1-p)^N/((k)_g q^r). This uses exact per-parent costs and exact child counts instead of bounding both on a coarse group. No independence between repair events is needed. Equal-fibre blowup gives the limit. Compare at identical q,p with previous doubleton certificate: exact N>=group min and exact R<=group upper. This gives a stronger bound for the same estimator; not global optimality, no novelty assertion, no root proof.

Replay below independently enumerates partitions, checks exact mass, reproduces all six old directed numerators at fixed q,p, and evaluates improved directed BigInt numerators. It uses the prior markdown receipt at commit 77ceeaaa77f60f7e75f90d9c400f373e0d8350cc, blob 68f324f1e39ded149ccdf5368ae4dc606aa25573. Ranks 14,20,32; gaps 5,6. Rank 50 not attempted. Explicit deletion enumeration for small cases and exhaustive two-coordinate comparisons test the greedy theorem. No native Lean credit.

## Replay (Node.js)
```js
function replay(old){
 const S=10n**30n,P=10n**12n,T=10n**18n,ceil=(a,b)=>(a+b-1n)/b;
 const fac=[1n];for(let i=1;i<=60;i++)fac.push(fac[i-1]*BigInt(i));
 const fall=(b,j)=>fac[b]/fac[b-j];
 function parts(k,fn){function rec(n,a,v){if(!n){fn(v);return}for(let b=a;b<=n;b++)rec(n-b,b,[...v,b])}rec(k,1,[])}
 function greedy(a,g){let c=1n;for(let b of a){let j=Math.min(b,g);c*=fall(b,j);g-=j;if(!g)break}return c}
 function count(a,g){let c=Array(g+1).fill(0n);c[0]=1n;for(let b of a){let d=Array(g+1).fill(0n);for(let i=0;i<=g;i++)for(let j=0;j<=Math.min(b,g-i);j++)d[i+j]+=c[i];c=d}return c[g]}
 function upPow(a,e){let v=S;while(e){if(e&1n)v=ceil(v*a,S);e>>=1n;if(e)a=ceil(a*a,S)}return v}
 let pairChecks=0,explicitParents=0,explicitChildren=0;
 for(let a=1;a<=20;a++)for(let b=a;b<=20;b++)for(let g=0;g<=a+b;g++)for(let j=Math.max(0,g-b);j<=Math.min(a,g);j++){if(greedy([a,b],g)>fall(a,j)*fall(b,g-j))throw Error("pair");pairChecks++}
 for(let k=4;k<=13;k++)parts(k,a=>{for(let g=1;g<=k-3;g++){let best=fac[k],cnt=0n;function rec(i,l,c){if(i===a.length){if(!l){if(c<best)best=c;cnt++;explicitChildren++}return}for(let j=0;j<=Math.min(a[i],l);j++)rec(i+1,l-j,c*fall(a[i],j))}rec(0,g,1n);if(best!==greedy(a,g)||cnt!==count(a,g))throw Error("explicit");explicitParents++}});
 let results=[];
 for(const row of old.results.filter(x=>x.r<=32)){
  const {r,g,q}=row,k=r+g,p=BigInt(row.p),D=fall(k,g)*BigInt(q)**BigInt(r),base=S*(P-p)/P;
  let qp=[1n];for(let i=1;i<=k;i++)qp.push(qp[i-1]*BigInt(q-i+1));
  let mass=0n,num=D*S*p/P,types=0,strict=0,cache=new Map(),coarse=num;
  function pow(n){if(!cache.has(n))cache.set(n,upPow(base,n));return cache.get(n)}
  function bal(t,n){let a=Math.floor(t/n),b=t%n;return BigInt(a)**BigInt(n-b)*BigInt(a+1)**BigInt(b)}
  parts(k,a=>{
    let s=a.length,u=a.filter(b=>b===1).length,v=a.filter(b=>b===2).length,h=s-u-v,n=k-u-2*v;
    let den=1n,run=0,last=0;for(let b of a){den*=fac[b];if(b===last)run++;else{den*=fac[run];run=1;last=b}}den*=fac[run];
    let w=qp[s]*fac[k]/den;if(w*den!==qp[s]*fac[k])throw Error("mass divisibility");mass+=w;types++;
    let N=count(a,g),R=greedy(a,g),N0=count([...Array(u).fill(1),...Array(v).fill(2),...(h?[...Array(h-1).fill(3),n-3*(h-1)]:[])],g);
    let R0=fall(k,g);if(u>=g)R0=1n;else if(s>=g)R0=bal(Math.floor((g-u)*(k-u)/(s-u)),g-u);if(R0>fall(k,g))R0=fall(k,g);
    let l=g-u;if(l>0){let alt=fall(k,g);if(l<=2*v)alt=2n**BigInt(Math.ceil(l/2));else if(l-2*v<=h){let z=l-2*v;alt=2n**BigInt(v)*bal(Math.floor(z*n/h),z)}if(alt<R0)R0=alt}
    if(N<N0||R>R0)throw Error("monotonicity");if(N>N0||R<R0)strict++;
    num+=w*R*pow(N);coarse+=w*R0*pow(N0);
  });
  if(mass!==BigInt(q)**BigInt(k)||coarse!==BigInt(row.upperNumerator)||D*S!==BigInt(row.upperDenominator)||num>=coarse)throw Error("baseline reproduction");
  results.push({r,g,q,p:String(p),types,strict,distinctExponents:cache.size,upperNumerator:String(num),upperDenominator:String(D*S),baselineNumerator:String(coarse),lower18:String((D*S-num)*T/(D*S)),previousLower18:row.lower18});
 }
 return {pairChecks,explicitParents,explicitChildren,results};
}
const fs=require('node:fs');const old=JSON.parse(fs.readFileSync(process.argv[2],'utf8').split('```json\n').at(-1).split('\n```')[0]);console.log(JSON.stringify(replay(old),null,2));
```

## Executed receipt
```json
{
  "pairChecks": 28105,
  "explicitParents": 2847,
  "explicitChildren": 148364,
  "results": [
    {
      "r": 14,
      "g": 5,
      "q": 304,
      "p": "4261202771",
      "types": 490,
      "strict": 313,
      "distinctExponents": 338,
      "upperNumerator": "373365725109646153345408729272785118623610701559735377729243259486720",
      "upperDenominator": "80337153479621152253713770583823650652160000000000000000000000000000000",
      "baselineNumerator": "373381993352762482171213829688477732687129367905393074886375664632576",
      "lower18": "995352514883361450",
      "previousLower18": "995352312383740643"
    },
    {
      "r": 14,
      "g": 6,
      "q": 320,
      "p": "2164539843",
      "types": 627,
      "strict": 433,
      "distinctExponents": 469,
      "upperNumerator": "7814098508902324578329160037411548785496316625191398836203533706752000",
      "upperDenominator": "3294700647768494072691425280000000000000000000000000000000000000000000000",
      "baselineNumerator": "7819612106758284207703356961314766726707835129149837399468686754662400",
      "lower18": "997628282704774764",
      "previousLower18": "997626609230172543"
    },
    {
      "r": 20,
      "g": 5,
      "q": 400,
      "p": "904392591",
      "types": 1958,
      "strict": 1542,
      "distinctExponents": 1075,
      "upperNumerator": "68296253219259657698808665553694503542825999383943533590961988015266650704292476064000",
      "upperDenominator": "70100463340486656000000000000000000000000000000000000000000000000000000000000000000000000",
      "baselineNumerator": "68296820157050941621308150801886025153208465033982972007549733796453341630449720400000",
      "lower18": "999025737492097073",
      "previousLower18": "999025729404592879"
    },
    {
      "r": 20,
      "g": 6,
      "q": 416,
      "p": "345135896",
      "types": 2436,
      "strict": 1986,
      "distinctExponents": 1602,
      "upperNumerator": "1490727845441324948166949170547842984982670818503142834921296716972131327626076874572800",
      "upperDenominator": "3993567436630358932858190645164834831391448130689565301145600000000000000000000000000000000",
      "baselineNumerator": "1490947744927490188778693441065240162304783779926676995613785425776554752583345235008000",
      "lower18": "999626717748204810",
      "previousLower18": "999626662684783532"
    },
    {
      "r": 32,
      "g": 5,
      "q": 592,
      "p": "104426822",
      "types": 21637,
      "strict": 20245,
      "distinctExponents": 6182,
      "upperNumerator": "300364321032176074963505049191255534676316078249906325285811504443853960654732530400272303213665344572955518650673044247040",
      "upperDenominator": "2709316495865642716702493972126012267765680218333889899243093371408563489090677541551633114071040000000000000000000000000000000",
      "baselineNumerator": "300364491826168718472773619765986808258243266325225992505876333095262592863817689799865638089823514735446600489966155707520",
      "lower18": "999889136495684234",
      "previousLower18": "999889136432644721"
    },
    {
      "r": 32,
      "g": 6,
      "q": 608,
      "p": "25872011",
      "types": 26015,
      "strict": 24537,
      "distinctExponents": 10827,
      "upperNumerator": "6657364224272258172985872222533247394654986363211934738958592332581427831398111254531237286856301996473329261805440762726400",
      "upperDenominator": "241692547580188207718210892560496350627507205846256134504097927624918635762863612238666883682795520000000000000000000000000000000",
      "baselineNumerator": "6657435276985406360033736950909147891108903442417449834435745793099997900805352735358357235576012260630790216364570549616640",
      "lower18": "999972455235831946",
      "previousLower18": "999972454941852203"
    }
  ]
}
```
