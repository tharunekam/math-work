# All-rank shared-clock interval paired-moment strengthening

Keep the construction, q, probability vector, pure-orbit repair and priority catalogue fixed. Write f(t)=1-A(1-p t)^(N-1) for one non-choice factor, A in [0,1], N>=1. Let E denote normalized uniform mean on [u,v]. Since the factors are nonnegative increasing, group the L identical factors as floor(L/2) copies of f^2 and L mod 2 copies of f. Apply common-variable family association to these grouped nonnegative increasing factors. This proves

    E product_b f_b^L_b >= product_b (E f_b^2)^floor(L_b/2) (E f_b)^(L_b mod 2).

Each factor dominates the previous mean-product bound because E f^2 >= (E f)^2 (variance nonnegative). For N>=1,

    E f^2 = 1-2 A J_N + A^2 J_(2N-1),

where J_N=E(1-p t)^(N-1). This is exact including N=1 and p=0. In the directed computation use the upper-rounded prefix A as a fixed surrogate; its survival factor is pointwise <= the actual one. With upper bound U on J_N and lower bound V on J_(2N-1), the scaled lower first moment is m=S-ceil(A_scaled*U/S); the scaled second moment is at least max(floor(m*m/S), S-2*ceil(A_scaled*U/S)+floor(A_scaled^2*V/S^2)). The lower mean V uses lower left and upper right endpoint powers, subtraction, then downward division, clamped to [0,S]. The old mean product, left rectangle and paired product are all valid lower bounds, so take their maximum on each interval. Thus the directed certificate cannot worsen the old result even with rounding. No assertion of independence of containing parents. All ranks k>r>2 and all admissible q; p=0 contributes no selected mass.

## Replay

Pinned inputs at edcbda86a30ea7d4f3babd5a2b4430c93b8dd3e6. Use the exact same predecessor inputs, grid, and replay function as occupancy-hybrid-shared-clock-reoptimization-20261211.md. Parse the last JSON blocks of occupancy-alternating-orbit-probability-20261211.md and occupancy-independent-selected-pruning-20261211.md as prior and prev, and occupancy-parent-specific-pruning-20261211.json as local. Starting from the original hybrid replay function, replace
```js
let sharedSaving=saving,sharedTypes=0,gridEvaluations=0;
```
with
```js
let sharedSaving=saving,previousSaving=saving,sharedTypes=0,gridEvaluations=0,pairEvaluations=0,improvedTypes=0;
```
Replace
```js
let integral=0n;for(let i=0;i+1<grid.length;i++){integral+=(grid[i+1]-grid[i])*survival(grid[i])/S}
```
with
```js
function intervalSurvival(t0,t1){
let dt=t1-t0,pp=S-z[j],a=S-pp*t0/S,b=S-ceil(pp*t1,S),al=S-ceil(pp*t0,S),bu=S-pp*t1/S,prod=S,paired=S,means=new Map(),lowerMeans=new Map();
for(let {n,L,pref} of inc[j]){
if(!means.has(n)){
let mean=n===1?S:ceil((power(a,BigInt(n),true)-power(b,BigInt(n),false))*S*S,BigInt(n)*pp*dt);
let left=power(a,BigInt(n-1),true);if(mean>left)mean=left;if(mean>S)mean=S;
if(mean<0n)throw Error("negative upper mean");means.set(n,mean);
}
let req=ceil(pref*means.get(n),S);if(req>S)req=S;
let m=S-req;
prod=prod*power(m,L,false)/S;
let pair=m*m/S;
if(L>=2n){
let n2=2*n-1;
if(!lowerMeans.has(n2)){
let num=power(al,BigInt(n2),false)-power(bu,BigInt(n2),true);
let lm=n2===1?S:(num<=0n?0n:num*S*S/(BigInt(n2)*pp*dt));if(lm>S)lm=S;lowerMeans.set(n2,lm);
}
let direct=S-2n*req+pref*pref*lowerMeans.get(n2)/(S*S);
if(direct>pair)pair=direct;
if(pair>S)throw Error("pair bound above one");
pairEvaluations++;
}
paired=paired*power(pair,L/2n,false)/S;if(L%2n)paired=paired*m/S;
if(!prod&&!paired)break;
}
return [prod,paired];
}
let integral=0n,oldIntegral=0n;for(let i=0;i+1<grid.length;i++){
let dt=grid[i+1]-grid[i],left=survival(grid[i]),[avg,pair]=intervalSurvival(grid[i],grid[i+1]);let base=avg>left?avg:left;oldIntegral+=dt*base/S;integral+=dt*(pair>base?pair:base)/S;
}
if(oldIntegral>surv[j])previousSaving+=F*cs[j].m*((S-z[j])*oldIntegral/S)-F*cs[j].m*((S-z[j])*surv[j]/S);
if(integral>(oldIntegral>surv[j]?oldIntegral:surv[j]))improvedTypes++;
```
Replace output field sequence "sharedTypes,gridEvaluations,repairNumerator" with "sharedTypes,gridEvaluations,pairEvaluations,improvedTypes,previousUpperNumerator:String(total-previousSaving),repairNumerator". Execute replay(prior,prev,local,[-18]). The predecessor interval numerators and denominators (last JSON block of occupancy-shared-clock-interval-association-20261211.md) were reproduced exactly in all four cases, with strict exact decrease of each upper numerator.

## Executed results

Rows (r,g,q,upper numerator,denominator,lower30,pair evaluations,improved types):

```json
[
[14,5,233,"4519070205717265130701269569330449951613008380877459672449253240320","1939407914173301164194248314791507169440000000000000000000000000000000","997669871215492291169631911240",29229,18],
[14,6,260,"150849460312864903968466067973555594874983072737396512961741245440000","180029276603985425171742720000000000000000000000000000000000000000000000","999162083727944472274983283764",43462,16],
[20,5,327,"683112899055473108315609017638575363361421713380448181886411915393950661148755414400","1245879715902469901500972011680325018065244995089933095600000000000000000000000000000000","999451702367141718012804487183",68329,35],
[20,6,361,"35532125764323994944682236213761364295525913876189307143833847677994120088776216448000","234227804722571656188599085653427002263502763919535476485600000000000000000000000000000000","999848300991394212998495130932",571168,148]
]
```

The bounds are 1-upper numerator/denominator; lower30 is downward truncation times 10^30. All four strict improvements are tiny (some below 18 decimal places). 712188 pair evaluations, 217 improved child types, eight exact predecessor numerator/denominator comparisons. Fixed q,p,repair and priority. No Lean credit for the continuous theorem or arithmetic, no global optimality or exact root claim.
