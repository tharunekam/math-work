# All-rank Harris repair deduplication

Symmetry-averaged Harris repair deduplication (all ranks). Let child occupancies be independently selected with class probabilities p_t<1. For each parent independently choose a uniformly random greedy repair among permutations of equal-size fibres at the greedy deletion boundary. Add its chosen child iff the parent is uncovered. Every parent is covered. For parent partition b the greedy repaired child has a unique partition c. If the boundary group contains n equal parts, e are exhausted and optionally one further part is partially deleted; the number m_b of distinct allowed repairs is binom(n,e) times (n-e if partial, otherwise 1). Let O_b and O_c be the numbers of labelled occupancies in the two orbits. Equivariance under q-label permutations gives exactly L_b=O_b m_b/O_c parents of type b with any fixed child c in their allowed set, by double counting incidence pairs. Let Q_b=prod_t(1-p_t)^N_bt denote uncovered probability. Conditional on c not initially selected, an eligible parent requests c with probability Q_b/((1-p_c)m_b). The event of NOT requesting c is increasing in the other selection indicators and the independent per-parent Bernoulli indicator that its repair is not c. Harris inequality for independent Bernoulli variables gives a lower bound on their intersection by the product of marginal probabilities. Hence final inclusion probability for c is at most 1 - (1-p_c) prod_{b repairing to c} (1-Q_b/((1-p_c)m_b))^L_b. Multiply by exact child orbit word mass divided by q^r and sum. Also take the minimum with the old repair union bound separately per orbit, then add initial selection mass. For p_c=1 no repair increment is needed. Harris follows by induction on independent coordinates: condition on the last coordinate, apply induction to conditional covariance, then use nonnegative covariance of two increasing functions of a single Bernoulli variable for the conditional means. Iterate intersection of increasing events. No independence of parent uncovered events is presumed. For a fixed child only one tie indicator per parent is used. This is a valid all-rank lower construction, not an exact density or global optimum. Replay uses previous support-stratified receipt at 1d9eb5f900bb1bc7f40b02f99dcd535fd29faf52, exact BigInt orbit counts, checks incidence integrality, exact mass identity and prior directed numerator. Round uncovered products UP and complement products DOWN at scale 10^30. Fixed q,p.

```js
function replay(old){
const S=10n**30n,P=10n**12n,T=10n**18n,ceil=(a,b)=>(a+b-1n)/b,fac=[1n];for(let i=1;i<=60;i++)fac.push(fac[i-1]*BigInt(i));
const fall=(a,b)=>fac[a]/fac[a-b],choose=(a,b)=>fall(a,b)/fac[b];
function parts(k,fn){function rec(n,a,v){if(!n){fn(v);return}for(let b=a;b<=n;b++)rec(n-b,b,[...v,b])}rec(k,1,[])}
function orbit(a,q){let d=1n,run=0,last=0,ff=1n;for(let i=0;i<a.length;i++)ff*=BigInt(q-i);for(let b of a){if(b===last)run++;else{d*=fac[run];run=1;last=b}}d*=fac[run];if(ff%d)throw Error("orbit");return ff/d}
function words(a,k){return fac[k]/a.reduce((v,b)=>v*fac[b],1n)}
function repair(a,g){let c=[],m=1n,R=1n;for(let i=0;i<a.length;){let b=a[i],j=i+1;while(j<a.length&&a[j]===b)j++;let n=j-i,e=Math.min(n,Math.floor(g/b));g-=e*b;R*=fac[b]**BigInt(e);let t=g>0&&e<n?g:0;if(t){R*=fall(b,t);g=0;}m*=choose(n,e)*BigInt(t?n-e:1);if(t)c.push(b-t);for(let l=e+Number(t>0);l<n;l++)c.push(b);i=j;}if(g)throw Error("repair");return {c:c.sort((a,b)=>a-b),m,R}}
const cls=(r,s)=>Math.min(3,r-s);
function counts(a,g,r){let c=Array.from({length:g+1},()=>Array(g+1).fill(0));c[0][0]=1;for(const b of a){let d=Array.from({length:g+1},()=>Array(g+1).fill(0));for(let i=0;i<=g;i++)for(let j=0;j<=i;j++)if(c[i][j])for(let x=0;x<=Math.min(b,g-i);x++)d[i+x][j+Number(x===b)]+=c[i][j];c=d}let n=[0,0,0,0];for(let j=0;j<=g;j++)if(c[g][j])n[cls(r,a.length-j)]+=c[g][j];return n}
function power(a,e,up){let v=S;while(e){if(e&1n)v=up?ceil(v*a,S):v*a/S;e>>=1n;if(e)a=up?ceil(a*a,S):a*a/S}return v}
let results=[];
for(const row of old.results){
const {r,g,q}=row,k=r+g,pp=row.p.map(BigInt),z=pp.map(p=>S*(P-p)/P),D=fall(k,g)*BigInt(q)**BigInt(r),cs=new Map(),caches=Array.from({length:4},()=>new Map());let parentMass=0n,childMass=0n,base=0n,types=0,edges=0,strictOrbits=0;
parts(r,a=>{if(a.length>q)return;const o=orbit(a,q),w=words(a,r)*o,t=cls(r,a.length);cs.set(a.join(","),{o,w,t,prod:S,union:0n});childMass+=w;base+=fall(k,g)*w*pp[t]*S/P});
parts(k,a=>{if(a.length>q)return;types++;let o=orbit(a,q),w=words(a,k)*o;parentMass+=w;const {c,m,R}=repair(a,g),C=cs.get(c.join(",")),n=counts(a,g,r);if(!C||!n[C.t]||o*m%C.o||w*R!==fall(k,g)*o*words(c,r))throw Error("incidence");let v=S;for(let t=0;t<4;t++){let cache=caches[t];if(!cache.has(n[t]))cache.set(n[t],power(z[t],BigInt(n[t]),true));v=ceil(v*cache.get(n[t]),S)}base+=w*R*v;C.union+=w*R*v;let cond=ceil(v*S,z[C.t]*m);if(cond>S)cond=S;const L=o*m/C.o;C.prod=C.prod*power(S-cond,L,false)/S;edges++});
if(parentMass!==BigInt(q)**BigInt(k)||childMass!==BigInt(q)**BigInt(r)||base!==BigInt(row.upperNumerator)||D*S!==BigInt(row.upperDenominator))throw Error("baseline");
let num=0n;for(const C of cs.values()){let repair=fall(k,g)*C.w*(z[C.t]-z[C.t]*C.prod/S);if(repair<C.union)strictOrbits++;num+=fall(k,g)*C.w*(S-z[C.t])+(repair<C.union?repair:C.union)}
if(num>=base)throw Error("no strict gain");
results.push({r,g,q,types,childOrbits:cs.size,incidences:edges,strictOrbits,upperNumerator:String(num),upperDenominator:String(D*S),baselineNumerator:String(base),lower18:String((D*S-num)*T/(D*S)),previousLower18:row.lower18});
}return {results}
}
const fs=require('node:fs');const old=JSON.parse(fs.readFileSync(process.argv[2],'utf8').split('```json\n').at(-1).split('\n```')[0]);console.log(JSON.stringify(replay(old),null,2));
```

## Executed receipt
```json
{
  "results": [
    {
      "r": 14,
      "g": 5,
      "q": 304,
      "types": 490,
      "childOrbits": 135,
      "incidences": 490,
      "strictOrbits": 135,
      "upperNumerator": "191050884641566631844888683358671892104242085920905789941198954496000",
      "upperDenominator": "80337153479621152253713770583823650652160000000000000000000000000000000",
      "baselineNumerator": "191130051168275486123741604777119879606852705548857510063060352289280",
      "lower18": "997621886308306531",
      "previousLower18": "997620900879731085"
    },
    {
      "r": 14,
      "g": 6,
      "q": 320,
      "types": 627,
      "childOrbits": 135,
      "incidences": 627,
      "strictOrbits": 135,
      "upperNumerator": "2802127818865479997091432045884871027741537256794661821984942161920000",
      "upperDenominator": "3294700647768494072691425280000000000000000000000000000000000000000000000",
      "baselineNumerator": "2804122915327314073684495835402370130570684373428598858681015012352000",
      "lower18": "999149504577672825",
      "previousLower18": "999148899030560924"
    },
    {
      "r": 20,
      "g": 5,
      "q": 400,
      "types": 1958,
      "childOrbits": 627,
      "incidences": 1958,
      "strictOrbits": 627,
      "upperNumerator": "39011894412956741665368799566038839807201336296844059254937065597080803564994560000000",
      "upperDenominator": "70100463340486656000000000000000000000000000000000000000000000000000000000000000000000000",
      "baselineNumerator": "39058226146747974108134666954398815462553917795946859701590852406491002033720829024000",
      "lower18": "999443485926427174",
      "previousLower18": "999442824993081182"
    },
    {
      "r": 20,
      "g": 6,
      "q": 416,
      "types": 2436,
      "childOrbits": 627,
      "incidences": 2436,
      "strictOrbits": 622,
      "upperNumerator": "614621188821595665753259990458061761152223328642581653961938051431983589437092659200000",
      "upperDenominator": "3993567436630358932858190645164834831391448130689565301145600000000000000000000000000000000",
      "baselineNumerator": "615833214596934008334324875488453841491707343234325860294110145864274186323188101683200",
      "lower18": "999846097205424883",
      "previousLower18": "999845793710919139"
    },
    {
      "r": 32,
      "g": 5,
      "q": 592,
      "types": 21637,
      "childOrbits": 8349,
      "incidences": 21637,
      "strictOrbits": 8349,
      "upperNumerator": "201618773399254470028479991168567119824563450740630278945432576998667606246775515106434563403342989012685416090828800000000",
      "upperDenominator": "2709316495865642716702493972126012267765680218333889899243093371408563489090677541551633114071040000000000000000000000000000000",
      "baselineNumerator": "202021953801112441820419630122134549640572058645951017174820336252479785765296594330941409384091793852608844260702717021440",
      "lower18": "999925583159550786",
      "previousLower18": "999925434346961902"
    },
    {
      "r": 32,
      "g": 6,
      "q": 608,
      "types": 26015,
      "childOrbits": 8349,
      "incidences": 26015,
      "strictOrbits": 8335,
      "upperNumerator": "3451674147993537565347775645231531821692388259657065018795687112137404634965655196616862487936010040053268223308595200000000",
      "upperDenominator": "241692547580188207718210892560496350627507205846256134504097927624918635762863612238666883682795520000000000000000000000000000000",
      "baselineNumerator": "3468436639231311774814485633370536815740531975609924388951003597348970623987639234523492699872435811052781655573429196784640",
      "lower18": "999985718739851304",
      "previousLower18": "999985649385246019"
    }
  ]
}
```
