# Paired interval moments for shared repair clocks

For all k>r>2 use the preceding full-partition hybrid shared repair construction, at fixed q, probabilities, pure-orbit repair assignments, and selected-child pruning priorities. For an absent distinguished child c, write f_b(t)=1-V_bc(1-t)^(N_bc-1), repeated L_bc times. These nonnegative increasing functions satisfy, on each interval I=[u,v] with normalized uniform mean E,

    E product_b f_b^L_bc >= product_b (E f_b^2)^floor(L_bc/2) (E f_b)^(L_bc mod 2).

Proof: group the identical factors into pairs, apply common-variable family association to the squares and leftover factors. Since E f^2 >= (E f)^2, this weakly improves the previous first-moment-only bound. For J_n=((1-u)^n-(1-v)^n)/(n(v-u)), the exact moments are E f=1-V J_N and E f^2=1-2 V J_N+V^2 J_(2N-1). Use the previously upper-rounded V as a fixed surrogate, yielding a pointwise lower survival factor. Round J_N up and J_(2N-1) down, then take the maximum of the resulting second-moment lower bound and the square of the lower first moment. Take the maximum of both interval products before rounding down the weighted sum. This is valid without independence of overlapping parent events. This is an application of the previously established paired selected-clock theorem to the repair side, not a new positive association inequality. No change to selected-child pruning.

## Exact replay delta

Start with the full replay from occupancy-hybrid-shared-repair-20261211.md at 755354b0c5b003b7103a2458cf117a411bfbdf86 (including paired selected pruning). Use exactly the same prior, prev, local, offsets [-18] and 10^30 scale. Apply the following literal edits (JS replace, first occurrence; verify each old string exists):
```js
rep("let independentRepair=total,sharedRepair=initial,repairTypes=0,repairEvals=0;","let independentRepair=total,sharedRepair=initial,repairTypes=0,repairEvals=0,newRepair=initial,newTypes=0,newEvals=0;");
rep("sharedRepair+=oldCost;continue","sharedRepair+=oldCost;newRepair+=oldCost;continue");
rep("let integral=0n;\nfor(let i=0;i+1<rg.length;i++)","let integral=0n,newIntegral=0n;\nfor(let i=0;i+1<rg.length;i++)");
rep("dt=v-u,prod=S,m=means[i];","dt=v-u,prod=S,paired=S,m=means[i],lm=new Map();");
rep("prod=prod*power(S-chance,L,false)/S;repairEvals++;if(!prod)break;",
"prod=prod*power(S-chance,L,false)/S;repairEvals++;\nlet first=S-chance,second=first*first/S;\nif(L>=2n){let n2=2*n-1;if(!lm.has(n2)){let num=power(S-u,BigInt(n2),false)-power(S-v,BigInt(n2),true);lm.set(n2,n2===1?S:(num<=0n?0n:num*S/(BigInt(n2)*dt)))}let direct=S-2n*chance+req*req*lm.get(n2)/(S*S);if(direct>second)second=direct;if(second>S)throw Error('second>1');newEvals++}\npaired=paired*power(second,L/2n,false)/S;if(L%2n)paired=paired*first/S;if(!prod&&!paired)break;");
rep("integral+=dt*prod/S;","integral+=dt*prod/S;newIntegral+=dt*(paired>prod?paired:prod)/S;");
rep("sharedRepair+=cost;","sharedRepair+=cost;\nlet newsurv=newIntegral>survival?newIntegral:survival;let nc=F*cs[j].m*(z[j]-z[j]*newsurv/S);if(nc>unions[j])nc=unions[j];if(nc>cost)throw Error('new worse');if(nc<cost)newTypes++;newRepair+=nc;");
rep("let best=sharedRepair-sharedSaving;","let oldBest=sharedRepair-sharedSaving;let best=newRepair-sharedSaving;");
rep("repairTypes,repairEvals,repairNumerator","repairTypes,repairEvals,oldBest:String(oldBest),newTypes,newEvals,repairNumerator");
```
Execute and assert oldBest and upperDenominator match the four previous shared-repair rows exactly and upperNumerator is strictly smaller in each case. All eight predecessor comparisons and four strict inequalities passed.

## Executed exact receipt

Rows r,g,q,upperNumerator,upperDenominator,lower30,newTypes,newEvals.
```json
[
[14,5,233,"4502943557601392446958180238488202719260589021744302475781980497920","1939407914173301164194248314791507169440000000000000000000000000000000","997678186458509512167961634895",102,28954],
[14,6,260,"150428669473080540233025131343333171719155036344970797043884978624000","180029276603985425171742720000000000000000000000000000000000000000000000","999164421074667860977501541025",104,36828],
[20,5,327,"680305642618910242001829001604562407490350308537884820414422732945348946532870359200","1245879715902469901500972011680325018065244995089933095600000000000000000000000000000","999453955599456788968083937353",501,119288],
[20,6,361,"35416578756195070415076825285669759754021909294154504184813738039796009208112112416000","234227804722571656188599085653427002263502763919535476485600000000000000000000000000000000","999848794301777520321091742930",511,148490]
]
```
Density at least 1-upperNumerator/upperDenominator. 333560 paired repair-factor evaluations, 1218 improved repair types. Tiny strict improvements at fixed parameters; no exact root, global optimum, or complete Lean formalization claimed.
