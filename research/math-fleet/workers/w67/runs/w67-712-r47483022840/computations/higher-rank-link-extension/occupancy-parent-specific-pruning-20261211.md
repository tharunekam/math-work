# All-rank parent-dependent priority pruning and exact residual objective

The preceding independent-parent selected-child pruning theorem imposed one global total order on child types. This restriction is unnecessary. For every parent partition type b choose a total order pi_b of its feasible child types. Each labelled parent uses its type's order and independent uniform permutations within each child type. Every parent still chooses a child and the pruned cover is valid. Permutation invariance under fibre labels remains intact.

For z_c=1-p_c, let A_bc=product of z_j^N_bj over types j preceding c in pi_b. Conditional on selecting a specified labelled child c, exchangeability gives the same parent choice probability t_bc=A_bc G_bc, where G_bc=(1-z_c^N_bc)/(N_bc p_c) for p_c>0; its geometric-average extension at p_c=0 is 1. The proof of the predecessor applies separately to every parent, conditioning on its independent permutation. The non-choice events are increasing in other selection coordinates; finite-family Harris and then averaging independent permutations give the saving

    S(pi)=sum_c M_c p_c product_b (1-t_bc)^L_bc,

with reverse incidence L_bc=O_b N_bc/O_c. The union/repair bound remains unchanged. Thus every global-order certificate embeds, with no assumption of independence of overlapping parent events.

## Exact residual best response and local adjacent swap

Fix all orders except one parent partition b. Write B_c=M_c p_c product_{a != b}(1-t_ac)^L_ac. Terms with N_bc=0 are constant. An exact best response for b maximizes sum_{c:N_bc>0} B_c (1-t_bc)^L_bc. A strict exact best-response process terminates because the product of the finite sets of orders is finite; it need not find a global maximum.

For adjacent child types i,j with shared preceding absence product A, let u=z_i^N_bi, v=z_j^N_bj, x=A G_bi, y=A G_bj. With i then j, the two factors are (1-x)^L_bi and (1-u y)^L_bj. With j then i they are (1-v x)^L_bi and (1-y)^L_bj. All other factors are unchanged because u v=v u. The exact gain from swapping is B_i[(1-v x)^L_bi-(1-x)^L_bi] - B_j[(1-u y)^L_bj-(1-y)^L_bj]. This is a two-term local certificate with no division by a possibly zero survival factor. The arbitrary-order residual formula also handles endpoints.

## Executed replay

Fixed q, full partition probabilities and repair assignments. Start from previous certified global order. Three approximate sweeps of parent-specific move-to-end candidates, with log survival sums and explicit zero-factor counts, followed by exact directed integer evaluation at scale 10^30 and selection of the better exact certificate. The floating-point search is heuristic and does not certify local/global optimality. All four exact rational bounds strictly improve, although the rank-20 gap-six bound is unchanged when truncated to 18 decimal places. All four preceding repair/Harris numerators, all four alternating union numerators, and all four preceding pruning savings reproduced. The published executed summary reports an empty unionReceiptDiscrepancies array: all four predecessor pruning union fields match the recomputation. The numerical certificates rely on the independently reproduced repair upper numerators and savings. No root, global-best, literature-priority or Lean verification claim.

Inputs: extract JSON executed receipts from occupancy-alternating-orbit-probability-20261211.md (commit 701c1054add4d7a0c67c859cb6231ee84790a5f6) and occupancy-independent-selected-pruning-20261211.md (commit ed0421bb97dfb8dfd4853f253e1ab0ad8c7561bb). Call replay(prior,prev). The executable source includes exact regression assertions.

```js
function replay(prior,prev){
const S=10n**30n,P=10n**12n,T=10n**18n,ceil=(a,b)=>(a+b-1n)/b,fac=[1n];for(let i=1;i<=60;i++)fac.push(fac[i-1]*BigInt(i));
function parts(k,fn){function rec(n,a,v){if(!n){fn(v);return}for(let b=a;b<=n;b++)rec(n-b,b,[...v,b])}rec(k,1,[])}
function groups(a){let out=[];for(let b of a){let x=out.at(-1);if(x&&x[0]===b)x[1]++;else out.push([b,1])}return out}
const sym=a=>groups(a).reduce((d,[b,n])=>d*fac[n],1n),words=(a,k)=>fac[k]/a.reduce((v,b)=>v*fac[b],1n),choose=(a,b)=>fac[a]/fac[a-b]/fac[b];
function greedy(a,g){let c=[];for(let b of a){let d=Math.min(b,g);g-=d;if(b>d)c.push(b-d)}return c.sort((a,b)=>a-b)}
function power(a,e,up){let v=S;while(e){if(e&1n)v=up?ceil(v*a,S):v*a/S;e>>=1n;if(e)a=up?ceil(a*a,S):a*a/S}return v}
let regressions=0;
for(let n=1;n<=12;n++)for(let d=1;d<=9;d++)for(let u=1;u<=d;u++){
let a=0n;for(let t=1;t<=n;t++)a+=choose(n,t)*BigInt(u)**BigInt(t)*BigInt(d-u)**BigInt(n-t);
if(a!==BigInt(d)**BigInt(n)-BigInt(d-u)**BigInt(n))throw Error("binomial identity");
let b=0n;for(let t=0;t<n;t++)b+=BigInt(d-u)**BigInt(t)*BigInt(d)**BigInt(n-1-t);
if(BigInt(u)*b!==a)throw Error("geometric identity");regressions++}
let results=[];
for(const row of prior.results){
let {r,g,q}=row,k=r+g,cs=[],map=new Map(),ps=[],ff=[1n],dr=BigInt(q)**BigInt(r),F=fac[k]/fac[r],D=F*dr,p=row.p.map(BigInt),z=p.map(v=>S*(P-v)/P);
for(let i=0;i<k;i++)ff.push(ff[i]*BigInt(q-i));
parts(r,a=>{let o=ff[a.length]/sym(a),w=words(a,r);map.set(a.join(","),cs.length);cs.push({a,o,w,m:o*w})});
let profiles=0,incidences=0,delCount=0n,pm=0n,changed=new Map(row.changedOrbits.map(x=>[x.parent.join(","),x.child.join(",")]));
parts(k,a=>{
let o=ff[a.length]/sym(a),w=words(a,k),gg=groups(a),nn=new Map(),child=[],j0=map.get(changed.get(a.join(","))||greedy(a,g).join(","));pm+=o*w;
function group(i,left,weight){if(i===gg.length){if(!left){let j=map.get([...child].sort((a,b)=>a-b).join(","));if(j===undefined)throw Error("child");nn.set(j,(nn.get(j)||0n)+weight);profiles++}return}
const [b,num]=gg[i];function alloc(x,remain,rest,mul){if(!x){let len=child.length;for(let z=0;z<remain;z++)child.push(b);group(i+1,rest,mul);child.length=len;return}
for(let z=0;z<=Math.min(remain,Math.floor(rest/x));z++){let len=child.length;if(b>x)for(let u=0;u<z;u++)child.push(b-x);alloc(x-1,remain-z,rest-z*x,mul*choose(remain,z));child.length=len}}
alloc(Math.min(b,left),num,left,weight)}
group(0,g,1n);
let terms=[...nn].map(([j,n])=>{if(o*n%cs[j].o)throw Error("incidence");return {j,n:Number(n),L:o*n/cs[j].o}});incidences+=terms.length;for(let n of nn.values())delCount+=n;
let t=terms.findIndex(x=>x.j===j0);if(t<0)throw Error("assigned");ps.push({a,o,w,terms,t});
});
if(pm!==BigInt(q)**BigInt(k)||cs.reduce((a,b)=>a+b.m,0n)!==dr)throw Error("mass");
let cache=z.map(()=>new Map()),low=z.map(()=>new Map()),prods=cs.map(()=>S),unions=cs.map(()=>0n),initial=0n;
function powZ(j,n,up){let m=(up?cache:low)[j];if(!m.has(n))m.set(n,power(z[j],BigInt(n),up));return m.get(n)}
for(let j=0;j<cs.length;j++)initial+=F*cs[j].m*(S-z[j]);
for(let a of ps){let v=S;for(let {j,n} of a.terms){v=ceil(v*powZ(j,n,true),S);if(v===0n)break}if(!v)continue;
let {j,n,L}=a.terms[a.t],m=BigInt(n);if(!z[j])throw Error("zero child");let cond=ceil(v*S,z[j]*m);if(cond>S)cond=S;
unions[j]+=F*a.o*cs[j].w*v;prods[j]=prods[j]*power(S-cond,L,false)/S}
let total=initial;for(let j=0;j<cs.length;j++){let repair=F*cs[j].m*(z[j]-z[j]*prods[j]/S);total+=repair<unions[j]?repair:unions[j]}
let union=initial+unions.reduce((a,b)=>a+b,0n),den=D*S;
if(total!==BigInt(row.upperNumerator)||union!==BigInt(row.unionNumerator)||den!==BigInt(row.upperDenominator))throw Error("baseline "+r+","+g);
let pp=p.map(x=>Number(x)/Number(P)),lz=pp.map(x=>Math.log1p(-x)),masses=cs.map(c=>Number(c.m)/Number(dr)),ids=cs.map((c,j)=>j);
let previous=prev.results.find(x=>x.r===r&&x.g===g),rr=ids.map(()=>0);previous.selectedOrder.forEach((j,i)=>rr[j]=i);
let orders=ps.map(b=>b.terms.slice().sort((a,b)=>rr[a.j]-rr[b.j])),baseOrders=orders.map(o=>o.map(x=>x.j).join(","));
let sums=ids.map(()=>0),zeros=ids.map(()=>0),factorEvaluations=0,accepted=0;
function factors(o){let lp=0;return o.map(({j,n,L})=>{let f=0;if(pp[j]>0){let tie=-Math.expm1(n*lz[j])/(n*pp[j]);f=Number(L)*Math.log1p(-Math.min(1,Math.exp(lp)*tie))}lp+=n*lz[j];factorEvaluations++;return f})}
function change(o,f,sgn){o.forEach(({j},i)=>{if(f[i]===-Infinity)zeros[j]+=sgn;else sums[j]+=sgn*f[i]})}
function score(o,f){return o.reduce((v,{j},i)=>v+(zeros[j]||f[i]===-Infinity?0:masses[j]*pp[j]*Math.exp(Math.min(0,sums[j]+f[i]))),0)}
let fs=orders.map(factors);orders.forEach((o,i)=>change(o,fs[i],1));
for(let pass=0;pass<3;pass++)for(let i=0;i<ps.length;i++){let old=orders[i],of=fs[i];change(old,of,-1);let best=old,bf=of,bs=score(old,of);
for(let t=0;t<old.length-1;t++){let j=old[t].j;if(!pp[j]||zeros[j]||masses[j]*pp[j]*Math.exp(Math.min(0,sums[j]))===0)continue;let o=[...old.slice(0,t),...old.slice(t+1),old[t]],f=factors(o),s=score(o,f);if(s>bs){best=o;bf=f;bs=s}}
if(best!==old)accepted++;orders[i]=best;fs[i]=bf;change(best,bf,1)}
let changes=orders.map((o,i)=>o.map(x=>x.j).join(",")===baseOrders[i]?null:{parent:ps[i].a,order:o.map(x=>x.j)}).filter(Boolean);
function exactSavings(local){let surv=ids.map(()=>S),used=0;
for(let [i,b] of ps.entries()){let pref=S;for(let {j,n,L} of local?orders[i]:b.terms.slice().sort((a,b)=>rr[a.j]-rr[b.j])){
if(p[j]&&surv[j]&&pref){let tie=ceil((S-powZ(j,n,false))*P,BigInt(n)*p[j]);if(tie>S)tie=S;
let request=ceil(pref*tie,S);if(request>S)request=S;surv[j]=surv[j]*power(S-request,L,false)/S;used++}
pref=ceil(pref*powZ(j,n,true),S)
}}
let savings=surv.map((v,j)=>F*cs[j].m*((S-z[j])*v/S)),amount=savings.reduce((a,b)=>a+b,0n);
return {amount,used,positive:savings.filter(x=>x>0n).length,top:savings.map((x,j)=>({partition:cs[j].a,numerator:String(x)})).sort((a,b)=>BigInt(a.numerator)>BigInt(b.numerator)?-1:BigInt(a.numerator)<BigInt(b.numerator)?1:0).slice(0,5)}}
let baseline=exactSavings(false),candidate=exactSavings(true);
if(baseline.amount!==BigInt(previous.savingNumerator))throw Error("previous saving mismatch "+r+","+g);
let best=candidate.amount>baseline.amount?candidate:baseline, bound=total-best.amount;
results.push({r,g,q,parents:ps.length,children:cs.length,profiles,incidences,previousLower18:previous.lower18,lower18:String((den-bound)*T/den),upperNumerator:String(bound),upperDenominator:String(den),unionNumerator:String(union),priorUpperNumerator:String(total),previousSavingNumerator:String(baseline.amount),candidateSavingNumerator:String(candidate.amount),savingNumerator:String(best.amount),factorEvaluations,accepted,changedParents:changes.length,changes:best===candidate?changes:[]});
}
return {geometricIdentityChecks:regressions,results}
}
```

## Executed receipt summary

```json
{
  "geometricIdentityChecks": 540,
  "unionReceiptDiscrepancies": [],
  "results": [
    {
      "r": 14,
      "g": 5,
      "q": 251,
      "parents": 490,
      "children": 135,
      "profiles": 17874,
      "incidences": 9054,
      "previousLower18": "997662936205554931",
      "lower18": "997662936205792041",
      "upperNumerator": "12846621753293489992144375736850458431901471830678200840092877720000",
      "upperDenominator": "5496906753308062268150025269675995155360000000000000000000000000000000",
      "unionNumerator": "12846657994435582993865376051019921800653385468664059659794296000000",
      "priorUpperNumerator": "12846621885211063874432828263891336711525101514578541010308307160000",
      "previousSavingNumerator": "130614204322782830863443949851370389570828581074481779200000",
      "candidateSavingNumerator": "131917573882288452527040878279623629683900340170215429440000",
      "savingNumerator": "131917573882288452527040878279623629683900340170215429440000",
      "factorEvaluations": 85320,
      "accepted": 204,
      "changedParents": 156
    },
    {
      "r": 14,
      "g": 6,
      "q": 278,
      "parents": 627,
      "children": 135,
      "profiles": 35040,
      "incidences": 14716,
      "previousLower18": "999160492004981328",
      "lower18": "999160492007982267",
      "upperNumerator": "385805347189535453063438113398299100942035384091566303086121697177600",
      "upperDenominator": "459561255947383958127129151401631993036800000000000000000000000000000000",
      "unionNumerator": "385805666076898778392455296486237289700570078903668225696460214150400",
      "priorUpperNumerator": "385805351639233409761002385254228810149959175236156131509846920857600",
      "previousSavingNumerator": "3070582799380227500727434198802286965861120863276464392960000",
      "candidateSavingNumerator": "4449697956697564271855929709207923791144589828423725223680000",
      "savingNumerator": "4449697956697564271855929709207923791144589828423725223680000",
      "factorEvaluations": 156849,
      "accepted": 325,
      "changedParents": 227
    },
    {
      "r": 20,
      "g": 5,
      "q": 345,
      "parents": 1958,
      "children": 627,
      "profiles": 128234,
      "incidences": 65068,
      "previousLower18": "999450741077894717",
      "lower18": "999450741077894718",
      "upperNumerator": "1998389244871614616842010864343666043161800231706894706553171653909647475214378608000",
      "upperDenominator": "3638337338630547438572113690435471133435783386230468750000000000000000000000000000000000",
      "unionNumerator": "1998390286874604614473355018259455777134958824153070093785738407425402365382279889600",
      "priorUpperNumerator": "1998389244955884383162209692025243682060269405640792680280615194471093183307060208000",
      "previousSavingNumerator": "84268600956021941797623988574296038808958136318583675889960072602471680000",
      "candidateSavingNumerator": "84269766320198827681577638898469173933897973727443540561445708092681600000",
      "savingNumerator": "84269766320198827681577638898469173933897973727443540561445708092681600000",
      "factorEvaluations": 428228,
      "accepted": 496,
      "changedParents": 379
    },
    {
      "r": 20,
      "g": 6,
      "q": 379,
      "parents": 2436,
      "children": 627,
      "profiles": 265505,
      "incidences": 110660,
      "previousLower18": "999848154824166474",
      "lower18": "999848154824166474",
      "upperNumerator": "94119499291745096871052699482641638555711100934638161092112628841526764141102834158400",
      "upperDenominator": "619838587397288296528215970798221037358906031368948900805600000000000000000000000000000000",
      "unionNumerator": "94119509741043030821357800504835271287853792743965966786331000726031243527299031738400",
      "priorUpperNumerator": "94119499295695910518163695680809814238820152555228919333228402874620732002746953985600",
      "previousSavingNumerator": "3950812030380654153666992421585748025796333104551029725132510236773406531200",
      "candidateSavingNumerator": "3950813647110996198168175683109051620590758241115774033093967861644119827200",
      "savingNumerator": "3950813647110996198168175683109051620590758241115774033093967861644119827200",
      "factorEvaluations": 6145119,
      "accepted": 4054,
      "changedParents": 1613
    }
  ]
}
```

## Parent-specific chosen orders

The complete resulting changed-parent order catalogue is in the sibling JSON receipt; untouched parents use the previous global order. All four exact certificates use the local catalogue.
