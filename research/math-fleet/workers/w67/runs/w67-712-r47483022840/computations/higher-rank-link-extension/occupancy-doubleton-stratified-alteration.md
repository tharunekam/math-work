# Doubleton-stratified alteration at arbitrary rank and deletion gap

W67 disjoint lower strand; root IN_PROGRESS. Extend the earlier exact group-extrema and variable-fibre estimators by distinguishing doubletons. Let k=r+g, q equal fibres; label a k-parent by occupancy b, support s, singleton count u and doubleton count v. Set h=s-u-v, n=k-u-2v. Write S_j(x)=1+x+...+x^j.

**Exact minimum distinct deletion children.** For h>0 the minimum over this group is
 N=[x^g] (1+x)^u S_2(x)^v S_3(x)^(h-1) S_(n-3(h-1))(x).
For h=0 omit the last two factors. Indeed the deletion vectors are counted by product S_(b_i). For 4<=a<=b, S_a S_b - S_(a-1) S_(b+1)=sum_(j=a)^b x^j, coefficientwise nonnegative. Concentrating all excess above three in one coordinate therefore minimizes every coefficient simultaneously; the final vector is realizable. The old support/singleton minimum N0 is obtained by concentrating above two without fixing v, so N>=N0.

**Cheapest repair upper bound.** Use the old distinct-coordinate bound R0: if u>=g, 1; if s>=g>u, balance g-u positive integers of total at most floor((g-u)(k-u)/(s-u)); otherwise (k)_g, always capped by (k)_g. Improve as follows. When l=g-u>0 and l<=2v, delete all singletons then exhaust floor(l/2) doubletons and if needed one additional point from a doubleton. Its falling-factorial cost is 2^ceil(l/2). When l>2v and w=l-2v<=h, exhaust all doubletons, then delete one from each of the w smallest large coordinates. Their sum is at most floor(w*n/h); balancing bounds their product by the corresponding balanced integer product. Multiply by 2^v. Take R=min(R0, any applicable alternative). All choices are realizable; the product bounds follow by exchanging two positive integers differing by >=2. Thus N>=N0 and R<=R0 pointwise.

**Group weight and all-rank construction.** Let H(h,n) count labelled words of length n on h specified labels each used at least three times. H(0,0)=1; H(h,n)=sum_(j>=3) binom(n,j) H(h-1,n-j). The parent word count is W=binom(q,s)binom(s,u)binom(s-u,v) k!/(2^v n!) H(h,n). Independently select each r-occupancy as missing with probability p, then repair every uncovered k-occupancy by adding its cheapest child. Every k-set is hit, including repeated fibres. The expected missing density is at most
 p + sum W R (1-p)^N / ((k)_g q^r).
The child word mass divided by parent word mass is precisely its falling-factorial deletion cost divided by (k)_g; the union bound on repairs establishes the formula. The deterministic finite occupancy choice exists by expectation; blow up equal fibres and take the limit. This strictly strengthens the analogous coarser independent-parent certificate whenever some positive-weight group has strict N or R improvement and 0<p<1.

**Numerical certificate.** Four ranks, gaps 5 and 6, five q choices each, approximate probability search only to choose a rational p; directed exact BigInt evaluation with scale 10^30. Compare the same q,p against the exact support/singleton count and the distinct-coordinate repair bound. Also compare against the optimally allocated old finite catalogue via its pinned upper score intervals (not rerunning old deficits), from occupancy-exact-real-capacity-potentials.md at d40aaf1623490bc7513d63c4be7c03b29e4a855c, blob 1566ba3113e8af23506b3e819ef8a8017cbd52f4. A strict comparison of missing fractions proves improvement over that catalogue at the indicated capacity, not a global best bound. No explicit large cover or Lean verdict.

## Replay (Node.js)
```js
function replay(old){
 const S=10n**30n,P=10n**12n,T=10n**18n,ceil=(a,b)=>(a+b-1n)/b;
 function bin(n,j){if(j<0||j>n)return 0n;j=Math.min(j,n-j);let v=1n;for(let i=1;i<=j;i++)v=v*BigInt(n-i+1)/BigInt(i);return v}
 function setup(r,g){
  let k=r+g,f=[1n];for(let i=1;i<=k;i++)f.push(f[i-1]*BigInt(i));let fall=f[k]/f[r];
  let B=Array.from({length:k+1},(_,i)=>Array.from({length:i+1},(_,j)=>bin(i,j)));
  let H=Array.from({length:k+1},()=>Array(k+1).fill(0n));H[0][0]=1n;
  for(let h=1;h<=k;h++)for(let n=3*h;n<=k;n++)for(let j=3;j<=n-3*(h-1);j++)H[h][n]+=B[n][j]*H[h-1][n-j];
  function count(a){let c=Array(g+1).fill(0n);c[0]=1n;for(let b of a){let d=Array(g+1).fill(0n);for(let i=0;i<=g;i++)for(let j=0;j<=Math.min(b,g-i);j++)d[i+j]+=c[i];c=d}return c[g]}
  function bal(total,n){let a=Math.floor(total/n),b=total%n;return BigInt(a)**BigInt(n-b)*BigInt(a+1)**BigInt(b)}
  function bounds(s,u,v){
   let h=s-u-v,n=k-u-2*v;let a=[...Array(u).fill(1),...Array(v).fill(2),...(h?[...Array(h-1).fill(3),n-3*(h-1)]:[])];
   let N=count(a),m=s-u,N0=count([...Array(u).fill(1),...(m?[...Array(m-1).fill(2),k-u-2*(m-1)]:[])]);
   let R0=fall;if(u>=g)R0=1n;else if(s>=g)R0=bal(Math.floor((g-u)*(k-u)/(s-u)),g-u);if(R0>fall)R0=fall;
   let R=R0,l=g-u;if(l>0){let alt=fall;if(l<=2*v)alt=2n**BigInt(Math.ceil(l/2));else if(l-2*v<=h){let w=l-2*v;alt=2n**BigInt(v)*bal(Math.floor(w*n/h),w)}if(alt<R)R=alt}
   if(N<N0||R>R0||N<1n)throw Error("group monotonicity");return {N,N0,R,R0}
  }
  let rows=[];for(let s=1;s<=k;s++)for(let u=0;u<=s;u++)for(let v=0;v<=s-u;v++){let h=s-u-v,n=k-u-2*v;if(n<0||!H[h][n])continue;let W=B[s][u]*B[s-u][v]*f[k]/(2n**BigInt(v)*f[n])*H[h][n];rows.push({s,u,v,W,...bounds(s,u,v)})}
  return {k,f,fall,rows,bounds,count}
 }
 function upPow(a,e){let v=S;while(e){if(e&1n)v=ceil(v*a,S);e>>=1n;if(e)a=ceil(a*a,S)}return v}
 let parents=0,children=0,groups=0,strictCount=0,strictRepair=0,candidates=0,results=[];
 for(let r=3;r<=5;r++)for(let g=1;g<=6;g++)for(let q=1;q<=4;q++){
  let z=setup(r,g),mass=new Map(),minN=new Map();
  function test(a){parents++;let s=a.filter(x=>x>0).length,u=a.filter(x=>x===1).length,v=a.filter(x=>x===2).length,key=[s,u,v].join(","),w=z.f[z.k]/a.reduce((x,y)=>x*z.f[y],1n),N=0n,R=z.fall;
   function del(i,l,p){if(i===q){if(!l){N++;children++;if(p<R)R=p}return}for(let j=0;j<=Math.min(l,a[i]);j++)del(i+1,l-j,p*z.f[a[i]]/z.f[a[i]-j])}del(0,g,1n);
   let b=z.bounds(s,u,v);if(N<b.N||R>b.R)throw Error("explicit bound");mass.set(key,(mass.get(key)||0n)+w);if(!minN.has(key)||N<minN.get(key))minN.set(key,N)
  }
  function rec(i,l,a){if(i===q-1)test([...a,l]);else for(let j=0;j<=l;j++)rec(i+1,l-j,[...a,j])}rec(0,z.k,[]);
  for(let x of z.rows.filter(x=>x.s<=q)){let key=[x.s,x.u,x.v].join(",");groups++;if(mass.get(key)!==x.W*bin(q,x.s)||minN.get(key)!==x.N)throw Error("group mass/minimum")}
 }
 for(let r of [14,20,32,50])for(let g of [5,6]){
  let z=setup(r,g),best=null;strictCount+=z.rows.filter(x=>x.N>x.N0).length;strictRepair+=z.rows.filter(x=>x.R<x.R0).length;
  for(let q of [2,4,8,12,16].map(x=>x*z.k)){
   candidates++;let rows=z.rows.map(x=>({...x,W:x.W*bin(q,x.s)})),D=z.fall*BigInt(q)**BigInt(r);
   if(rows.reduce((a,x)=>a+x.W,0n)!==BigInt(q)**BigInt(z.k))throw Error("mass");
   let arr=rows.map(x=>[Number(x.W*x.R*S/D)/Number(S),Number(x.N)]);
   const ap=p=>p+arr.reduce((a,[w,n])=>a+w*Math.exp(n*Math.log1p(-p)),0);
   let lo=0,hi=1;for(let j=0;j<75;j++){let x=(2*lo+hi)/3,y=(lo+2*hi)/3;if(ap(x)<ap(y))hi=y;else lo=x}
   let p=BigInt(Math.max(1,Math.round((lo+hi)/2*Number(P)))),base=S*(P-p)/P,num=D*S*p/P,coarse=num;
   let cache=new Map(),pow=n=>{if(!cache.has(n))cache.set(n,upPow(base,n));return cache.get(n)};
   for(let x of rows){num+=x.W*x.R*pow(x.N);coarse+=x.W*x.R0*pow(x.N0)}
   let den=D*S;if(num>coarse)throw Error("coarse regression");if(!best||num*best.den<best.num*den)best={q,p,num,den,coarse,groups:rows.length};
  }
  let cat=old.results.find(x=>x.r===r),cap=r+g-1,e=BigInt(r-1),dp=[0n];for(let j=1;j<=cap;j++){let b=0n;for(let x of cat.types)if(x.capacity<=j){let v=dp[j-x.capacity]+BigInt(x.hi);if(v>b)b=v}dp.push(b)}
  let prior=dp[cap],scale=BigInt(old.scale),strict=best.num*prior**e<best.den*scale**e;
  results.push({r,g,q:best.q,p:String(best.p),groups:best.groups,upperNumerator:String(best.num),upperDenominator:String(best.den),coarseNumerator:String(best.coarse),lower18:String((best.den-best.num)*T/best.den),coarseLower18:String((best.den-best.coarse)*T/best.den),oldCatalogueUpperScore:String(prior),oldCatalogueDensityUpper18:String((prior**e-scale**e)*T/prior**e),strictOverOldCatalogue:strict});
 }
 return {parents,children,groups,strictCount,strictRepair,candidates,scale:String(S),probabilityDenominator:String(P),results}
}
const fs=require("node:fs");const old=JSON.parse(fs.readFileSync(process.argv[2],"utf8").split("```json\n").at(-1).split("\n```")[0]);console.log(JSON.stringify(replay(old),null,2));
```

## Executed receipt
```json
{
  "parents": 3780,
  "children": 27440,
  "groups": 455,
  "strictCount": 11580,
  "strictRepair": 3834,
  "candidates": 40,
  "scale": "1000000000000000000000000000000",
  "probabilityDenominator": "1000000000000",
  "results": [
    {
      "r": 14,
      "g": 5,
      "q": 304,
      "p": "4261202771",
      "groups": 214,
      "upperNumerator": "373381993352762482171213829688477732687129367905393074886375664632576",
      "upperDenominator": "80337153479621152253713770583823650652160000000000000000000000000000000",
      "coarseNumerator": "377595953814477325546137844485576359385129876995783785026476375696640",
      "lower18": "995352312383740643",
      "coarseLower18": "995299858938737967",
      "oldCatalogueUpperScore": "1467534400235034179520969095907",
      "oldCatalogueDensityUpper18": "993171076831377813",
      "strictOverOldCatalogue": true
    },
    {
      "r": 14,
      "g": 6,
      "q": 320,
      "p": "2164539843",
      "groups": 248,
      "upperNumerator": "7819612106758284207703356961314766726707835129149837399468686754662400",
      "upperDenominator": "3294700647768494072691425280000000000000000000000000000000000000000000000",
      "coarseNumerator": "8205771499462762178333710322893747444535727762860643467595462130176000",
      "lower18": "997626609230172543",
      "coarseLower18": "997509403015105319",
      "oldCatalogueUpperScore": "1467534400235034179520969095907",
      "oldCatalogueDensityUpper18": "993171076831377813",
      "strictOverOldCatalogue": true
    },
    {
      "r": 20,
      "g": 5,
      "q": 400,
      "p": "904392591",
      "groups": 471,
      "upperNumerator": "68296820157050941621308150801886025153208465033982972007549733796453341630449720400000",
      "upperDenominator": "70100463340486656000000000000000000000000000000000000000000000000000000000000000000000000",
      "coarseNumerator": "68567038562158634949249525057379435143841771120758740749374255946822319277281550240000",
      "lower18": "999025729404592879",
      "coarseLower18": "999021874673935890",
      "oldCatalogueUpperScore": "1382290203420515697661635811576",
      "oldCatalogueDensityUpper18": "997868847007710472",
      "strictOverOldCatalogue": true
    },
    {
      "r": 20,
      "g": 6,
      "q": 416,
      "p": "345135896",
      "groups": 528,
      "upperNumerator": "1490947744927490188778693441065240162304783779926676995613785425776554752583345235008000",
      "upperDenominator": "3993567436630358932858190645164834831391448130689565301145600000000000000000000000000000000",
      "coarseNumerator": "1519099463517425176105530340001740687676199766390528321239767794605735225847383574848000",
      "lower18": "999626662684783532",
      "coarseLower18": "999619613418923710",
      "oldCatalogueUpperScore": "1382290203420515697661635811576",
      "oldCatalogueDensityUpper18": "997868847007710472",
      "strictOverOldCatalogue": true
    },
    {
      "r": 32,
      "g": 5,
      "q": 592,
      "p": "104426822",
      "groups": 1480,
      "upperNumerator": "300364491826168718472773619765986808258243266325225992505876333095262592863817689799865638089823514735446600489966155707520",
      "upperDenominator": "2709316495865642716702493972126012267765680218333889899243093371408563489090677541551633114071040000000000000000000000000000000",
      "coarseNumerator": "300595035544508131104543006353982997286994311902467789464310124171458142247230445298527539502285916542799328438053164553600",
      "lower18": "999889136432644721",
      "coarseLower18": "999889051339700175",
      "oldCatalogueUpperScore": "1272567481331781588293976723549",
      "oldCatalogueDensityUpper18": "999431285186013344",
      "strictOverOldCatalogue": true
    },
    {
      "r": 32,
      "g": 6,
      "q": 608,
      "p": "25872011",
      "groups": 1601,
      "upperNumerator": "6657435276985406360033736950909147891108903442417449834435745793099997900805352735358357235576012260630790216364570549616640",
      "upperDenominator": "241692547580188207718210892560496350627507205846256134504097927624918635762863612238666883682795520000000000000000000000000000000",
      "coarseNumerator": "6684661661329602970791400569993723498681266263933010142708289396473437249066955819362902193641203938845697136029778044517120",
      "lower18": "999972454941852203",
      "coarseLower18": "999972342293015419",
      "oldCatalogueUpperScore": "1272567481331781588293976723549",
      "oldCatalogueDensityUpper18": "999431285186013344",
      "strictOverOldCatalogue": true
    },
    {
      "r": 50,
      "g": 5,
      "q": 880,
      "p": "12571735",
      "groups": 4771,
      "upperNumerator": "9231842827003269787670439821192468078488147650361728351465814915444032683002603280136696691812138069052655207505946873833266506110177586939154411791177616730820301887083945568310400",
      "upperDenominator": "699422253547769487695844455144464739957881650881753180676149124291137162909239431174307914975063853498368000000000000000000000000000000000000000000000000000000000000000000000000000000000",
      "coarseNumerator": "9233142253598589730945753889843855702653032897221198343842977859937207688962169938767154281291026413925454101907682598938335351966727031664090447731055906451725212534119346176048000",
      "lower18": "999986800759083407",
      "coarseLower18": "999986798901226313",
      "oldCatalogueUpperScore": "1205249953113797157854851382065",
      "oldCatalogueDensityUpper18": "999893531542958227",
      "strictOverOldCatalogue": true
    },
    {
      "r": 50,
      "g": 6,
      "q": 896,
      "p": "1988829",
      "groups": 5033,
      "upperNumerator": "201606122456043720793571818200114382935806414709611808317220749460421532938541437928613380758071000669999486709187505358194783721406514845774715428176444374881164023132915346267422720",
      "upperDenominator": "96426043803466168408558967514757525141207602147751264759601837601094447545107935306317313882282289702346501038789577189199857979501315359319404027450406993920000000000000000000000000000000",
      "coarseNumerator": "201767845628003643811439855791846148953187736073944805433614665982114013636622730051883153024944357841037459961513859375064941639732924225781507276649784040094126618118274291516395520",
      "lower18": "999997909215036687",
      "coarseLower18": "999997907537863533",
      "oldCatalogueUpperScore": "1205249953113797157854851382065",
      "oldCatalogueDensityUpper18": "999893531542958227",
      "strictOverOldCatalogue": true
    }
  ]
}
```
