# All-rank shared-clock interval association refinement

Keep the previous hybrid construction, fixed fibre count, selection probabilities, repair orbits and parent-specific priority orders. For a selected child c, let f_b(t)=1-A_bc(1-p_c t)^(N_bc-1) be its non-choice factor, repeated L_bc times. All factors are nonnegative increasing. On any interval [u,v] with normalized uniform measure, the common-variable covariance identity from the preceding theorem and finite induction give

    integral_u^v product_b f_b(t)^L_bc dt >= (v-u) product_b (mean_[u,v] f_b)^L_bc.

This dominates the left-rectangle bound on each interval, since each mean is at least its left endpoint. The individual factor mean is 1-A_bc J, where, for N=N_bc>=1 and p=p_c>0,

    J=((1-p u)^N-(1-p v)^N)/(N p (v-u)).

At N=1 or p=0, J=1. The formula follows by antiderivative; no independence between distinct parents is asserted. The previous dyadic intervals suffice, and the new bound takes the maximum with the previous independent-permutation lower bound. This applies for all k>r>2. On each interval compute an upper bound for J by upper rounding the left endpoint power, lower rounding the right endpoint power, and upward division. Cap the upper bound by the old upper left endpoint and 1. Round survival factors and products downward, and take a maximum with the original left rectangle before summing lower-rounded rectangles. All values use integer scale 10^30 and probability denominator 10^12. Only the four previous best q values are evaluated; all four preceding shared-saving, repair, union and denominator numerators reproduced exactly. No new root proof or literature-priority claim.

## Exact replay delta
Inputs pinned at 4a5c211d350aadbd762dc6e151aec7856235de4b. Use the last JSON blocks of occupancy-alternating-orbit-probability-20261211.md and occupancy-independent-selected-pruning-20261211.md as prior and prev, full occupancy-parent-specific-pruning-20261211.json as local. Extract the executable replay function in occupancy-hybrid-shared-clock-reoptimization-20261211.md (blob a0ced0d051518546174e465bd2d8b9d927b1b7fe). Apply the following literal edits.

Replace
```js
let sharedSaving=saving,sharedTypes=0,gridEvaluations=0;
```
with
```js
let sharedSaving=saving,oldSharedSaving=saving,sharedTypes=0,gridEvaluations=0,intervalEvaluations=0,improvedTypes=0;
```

Replace
```js
let integral=0n;for(let i=0;i+1<grid.length;i++){integral+=(grid[i+1]-grid[i])*survival(grid[i])/S}
```
with
```js
function intervalSurvival(t0,t1){
let dt=t1-t0,pp=S-z[j],a=S-pp*t0/S,b=S-ceil(pp*t1,S),prod=S,means=new Map();
for(let {n,L,pref} of inc[j]){
if(!means.has(n)){
let mean=n===1?S:ceil((power(a,BigInt(n),true)-power(b,BigInt(n),false))*S*S,BigInt(n)*pp*dt);
let left=power(a,BigInt(n-1),true);if(mean>left)mean=left;if(mean>S)mean=S;
if(mean<0n)throw Error("negative upper mean");means.set(n,mean);
}
let req=ceil(pref*means.get(n),S);if(req>S)req=S;
prod=prod*power(S-req,L,false)/S;intervalEvaluations++;if(!prod)break;
}return prod;
}
let integral=0n,oldIntegral=0n;for(let i=0;i+1<grid.length;i++){
let dt=grid[i+1]-grid[i],left=survival(grid[i]),avg=intervalSurvival(grid[i],grid[i+1]);oldIntegral+=dt*left/S;integral+=dt*(avg>left?avg:left)/S;
}
if(oldIntegral>surv[j])oldSharedSaving+=F*cs[j].m*((S-z[j])*oldIntegral/S)-F*cs[j].m*((S-z[j])*surv[j]/S);
if(integral>(oldIntegral>surv[j]?oldIntegral:surv[j]))improvedTypes++;
```
Replace the output field sequence "sharedTypes,gridEvaluations,repairNumerator" with "sharedTypes,gridEvaluations,intervalEvaluations,improvedTypes,oldSharedSavingNumerator:String(oldSharedSaving),repairNumerator". Execute replay(prior,prev,local,[-18]). Assert equality of oldSharedSavingNumerator with prior best.sharedSavingNumerator and equality of repairNumerator, unionNumerator, upperDenominator with prior best, and strict decrease of upperNumerator.

## Executed exact receipt
Each row lists (r,g,q,upperNumerator,upperDenominator,lower30,intervalEvaluations,improvedTypes). Density is at least 1-upperNumerator/upperDenominator; lower30 is downward truncation scaled by 10^30.

```json
[
[14,5,233,"4519070205717265143394305161870250000158619782003594211042141561600","1939407914173301164194248314791507169440000000000000000000000000000000","997669871215492291163087111923",30821,20],
[14,6,260,"150849460312864904007417684826146367019831628924831946142739317760000","180029276603985425171742720000000000000000000000000000000000000000000000","999162083727944472274766921084",45383,18],
[20,5,327,"683112899055473108324462192423166426558128834301150767543681908995203909595667214400","1245879715902469901500972011680325018065244995089933095600000000000000000000000000000000","999451702367141718012797381220",73571,36],
[20,6,361,"35532125764323994944700754795443523510715394219842333439297250454583438222398705408000","234227804722571656188599085653427002263502763919535476485600000000000000000000000000000000","999848300991394212998495051870",606374,154]
]
```

All 16 predecessor comparisons and four strict rational improvement assertions passed. Fixed q,p,repair and priority order. The new interval evaluation is a mathematical proof plus executed integer certificate, not Lean-verified.
