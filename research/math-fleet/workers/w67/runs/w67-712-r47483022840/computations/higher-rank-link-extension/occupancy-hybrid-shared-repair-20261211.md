# All-rank hybrid shared repair clocks for full partition and non-greedy pure-orbit assignments

This extends the December 9 all-parent shared-priority repair theorem (occupancy-support-all-parent-harris.md) to the current full child-partition probability vector and arbitrary stored pure-orbit repair assignment, with simultaneous independent selected-child pruning. It is not a claim that shared repair clocks themselves are new.

Fix any k>r>2 and admissible q. For each parent type b, choose one admissible child type c(b). For a labelled parent, eligible repairs are precisely all its N_bc labelled children of type c(b). Conditional on a fixed labelled child a of type c being initially absent, the probability that a containing parent b with c(b)=c has all its other children initially absent is

    V_bc = product_j z_j^(N_bj - 1_(j=c)),  z_j=1-p_j.

For z_c>0 this also equals Q_b/z_c; if z_c=0 there is no additional repair cost. For every type c independently choose either the previous independent uniform repair permutations or shared independent uniform repair clocks per labelled child. In the shared mode, every uncovered parent assigned to type c chooses its eligible child of lowest repair clock. Conditional on a's repair clock t, its request probability from b is exactly V_bc (1-t)^(N_bc-1). All non-request events are increasing in the other children's selection bits and competing-earlier-clock bits; these are independent across children and between the two families, conditional on t and a's absence. Finite-family Harris therefore gives a lower conditional survival probability product_b (1-V_bc(1-t)^(N_bc-1))^L_bc, L_bc=O_b N_bc/O_c. The new repair survival bound is its integral. The independent mode bound is product_b (1-V_bc/N_bc)^L_bc. All factors are nonnegative increasing in t; common-variable association proves the integrated bound dominates the independent one. Directed certificates may take the larger of the two survival lower bounds, and union repair cost remains a valid alternative for either mode. Per-type choices are compatible because a parent repairs in a single fixed orbit.

Initial Bernoulli selections and selected-child choice clocks are independent of the repair clocks. The chosen-child pruning theorem is unchanged: initially covered parents choose an initially selected child according to the existing stored type priority and tie mechanism; uncovered parents request only initially absent children. Retain the union of actual chosen selected children and actual repair children, which covers every parent. The previously certified pruning saving is subtracted from the improved initial-plus-repair upper bound. Thus combining the two separate per-type maxima is valid, not an assumption that the corresponding events are independent.

For intervals [u,v] use normalized association with exact mean competition ((1-u)^N-(1-v)^N)/(N(v-u)). Compute V_bc by the minimum of an upper rounded Q_b/z_c and an upper rounded direct excluded-exponent product. The grid contains 0,1, 2^-i and 1-2^-i for 1<=i<=20, and j/32 for 1<=j<32, sorted and deduplicated. Each mean rounded upward, each survival product and interval integral downward. Exact BigInt scale 10^30. All four q,p, repair assignments, and selected-child priority catalogues are fixed. Old paired-pruning bound reproduced exactly; strict exact gain in every case.

## Replay delta

Inputs and original hybrid replay as in occupancy-interval-paired-moments-20261211.md at 936caa354240216dcd7b642c09dfd858b18be65e. First apply that file's three literal replacements to the original hybrid replay. Then replace "let cache=z.map" with "let repairInc=cs.map(()=>[]);let cache=z.map". Replace
```js
unions[j]+=F*a.o*cs[j].w*v;prods[j]=prods[j]*power(S-cond,L,false)/S
```
with
```js
let req=ceil(v*S,z[j]);if(req>S)req=S;
let direct=S;for(let t of a.terms)direct=ceil(direct*powZ(t.j,t.n-(t.j===j?1:0),true),S);
if(direct<req)req=direct;
repairInc[j].push({n,L,req});
unions[j]+=F*a.o*cs[j].w*v;prods[j]=prods[j]*power(S-cond,L,false)/S
```
Insert immediately after "let union=initial+unions.reduce((a,b)=>a+b,0n),den=D*S;":
```js
let independentRepair=total,sharedRepair=initial,repairTypes=0,repairEvals=0;
let rg=[0n,S];for(let i=1;i<=20;i++){let a=S/(2n**BigInt(i));rg.push(a,S-a)}for(let i=1;i<32;i++)rg.push(S*BigInt(i)/32n);
rg=[...new Set(rg)].sort((a,b)=>a<b?-1:a>b?1:0);
let means=rg.slice(1).map((v,i)=>new Map());
for(let j=0;j<cs.length;j++){
let oldRepair=F*cs[j].m*(z[j]-z[j]*prods[j]/S);
let oldCost=oldRepair<unions[j]?oldRepair:unions[j];
if(!repairInc[j].length||!z[j]||!oldCost){sharedRepair+=oldCost;continue}
let integral=0n;
for(let i=0;i+1<rg.length;i++){
let u=rg[i],v=rg[i+1],dt=v-u,prod=S,m=means[i];
for(let {n,L,req} of repairInc[j]){
if(!m.has(n)){let mean=n===1?S:ceil((power(S-u,BigInt(n),true)-power(S-v,BigInt(n),false))*S,BigInt(n)*dt);if(mean>S)mean=S;m.set(n,mean)}
let chance=ceil(req*m.get(n),S);if(chance>S)chance=S;
prod=prod*power(S-chance,L,false)/S;repairEvals++;if(!prod)break;
}
integral+=dt*prod/S;
}
let survival=integral>prods[j]?integral:prods[j];
let candidate=F*cs[j].m*(z[j]-z[j]*survival/S);
let cost=candidate<unions[j]?candidate:unions[j];
if(cost>oldCost)throw Error("repair worsened");
if(cost<oldCost)repairTypes++;
sharedRepair+=cost;
}
```
Replace "let best=total-sharedSaving;" with "let pairedBaseline=total-sharedSaving;let best=sharedRepair-sharedSaving;". Replace "sharedTypes,gridEvaluations,pairEvaluations,improvedTypes,previousUpperNumerator:String(total-previousSaving),repairNumerator" with "sharedTypes,gridEvaluations,pairEvaluations,improvedTypes,previousUpperNumerator:String(total-previousSaving),pairedBaseline:String(pairedBaseline),sharedRepairNumerator:String(sharedRepair),repairGain:String(independentRepair-sharedRepair),repairTypes,repairEvals,repairNumerator". Execute replay(prior,prev,local,[-18]), asserting pairedBaseline and denominator equal the four previous exact rows and each upper numerator strictly smaller.

## Executed exact receipt

Rows (r,g,q,upperNumerator,upperDenominator,lower30,repairTypes,repairEvals):

```json
[
[14,5,233,"4502943557601468465847154795925814850087999568513967280400328289280","1939407914173301164194248314791507169440000000000000000000000000000000","997678186458509472971004450691",132,29264],
[14,6,260,"150428669473080567721821033550040648170556259798545104844852920896000","180029276603985425171742720000000000000000000000000000000000000000000000","999164421074667860824810843041",132,37076],
[20,5,327,"680305642618912647535688693852506364277678220575894081050937618329219290469926159200","1245879715902469901500972011680325018065244995089933095600000000000000000000000000000000","999453955599456787037292522269",601,120280],
[20,6,361,"35416578756195071480429902820376646145110947502067795285782478506214447753105817888000","234227804722571656188599085653427002263502763919535476485600000000000000000000000000000000","999848794301777520316543379943",601,149234]
]
```

Each density is at least 1-upperNumerator/upperDenominator. Four exact predecessor numerator and four denominator comparisons passed; 335854 repair-factor evaluations; 1466 strictly improved child-type repair costs. The new shared repair certificate is substantially stronger than paired selected-child pruning alone. No global optimum, literature priority, full Lean proof or exact limiting density claimed.
