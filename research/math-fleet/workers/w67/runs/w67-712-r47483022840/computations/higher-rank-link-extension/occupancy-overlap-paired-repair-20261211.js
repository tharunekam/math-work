function replay(prior,prev,local,offsets){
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
for(const row of prior.results)for(const off of offsets){
let {r,g}=row,q=row.q+off,k=r+g,cs=[],map=new Map(),ps=[],ff=[1n],dr=BigInt(q)**BigInt(r),F=fac[k]/fac[r],D=F*dr,p=row.p.map(BigInt),z=p.map(v=>S*(P-v)/P);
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
let repairInc=cs.map(()=>[]);let cache=z.map(()=>new Map()),low=z.map(()=>new Map()),prods=cs.map(()=>S),unions=cs.map(()=>0n),initial=0n;
function powZ(j,n,up){let m=(up?cache:low)[j];if(!m.has(n))m.set(n,power(z[j],BigInt(n),up));return m.get(n)}
for(let j=0;j<cs.length;j++)initial+=F*cs[j].m*(S-z[j]);
for(let a of ps){let v=S;for(let {j,n} of a.terms){v=ceil(v*powZ(j,n,true),S);if(v===0n)break}if(!v)continue;
let {j,n,L}=a.terms[a.t],m=BigInt(n);if(!z[j])throw Error("zero child");let cond=ceil(v*S,z[j]*m);if(cond>S)cond=S;
let req=ceil(v*S,z[j]);if(req>S)req=S;
let direct=S;for(let t of a.terms)direct=ceil(direct*powZ(t.j,t.n-(t.j===j?1:0),true),S);
if(direct<req)req=direct;
repairInc[j].push({n,L,req,par:a.a,terms:a.terms});
unions[j]+=F*a.o*cs[j].w*v;prods[j]=prods[j]*power(S-cond,L,false)/S}
let total=initial;for(let j=0;j<cs.length;j++){let repair=F*cs[j].m*(z[j]-z[j]*prods[j]/S);total+=repair<unions[j]?repair:unions[j]}
let union=initial+unions.reduce((a,b)=>a+b,0n),den=D*S;
let independentRepair=total,sharedRepair=initial,repairTypes=0,repairEvals=0,newRepair=initial,newTypes=0,newEvals=0,overlapRepair=initial,overlapTypes=0,overlapEvals=0,overlapGroups=0,overlapPairs=0n;
let rg=[0n,S];for(let i=1;i<=20;i++){let a=S/(2n**BigInt(i));rg.push(a,S-a)}for(let i=1;i<32;i++)rg.push(S*BigInt(i)/32n);
rg=[...new Set(rg)].sort((a,b)=>a<b?-1:a>b?1:0);
let means=rg.slice(1).map((v,i)=>new Map());
for(let j=0;j<cs.length;j++){
let oldRepair=F*cs[j].m*(z[j]-z[j]*prods[j]/S);
let oldCost=oldRepair<unions[j]?oldRepair:unions[j];
if(!repairInc[j].length||!z[j]||!oldCost){sharedRepair+=oldCost;newRepair+=oldCost;overlapRepair+=oldCost;continue}
let integral=0n,newIntegral=0n,overlapIntegral=0n;
function bcLarge(a,b){if(b<0||a<b)return 0n;let v=1n;for(let i=1;i<=b;i++)v=v*BigInt(a-i+1)/BigInt(i);return v}
function intersectionCounts(w){let gg=groups(w),nn=new Map(),child=[];
function group(i,left,weight){if(i===gg.length){if(!left){let jj=map.get([...child].sort((a,b)=>a-b).join(","));if(jj===undefined)throw Error("intersection child");nn.set(jj,(nn.get(jj)||0n)+weight)}return}
const [b,num]=gg[i];function alloc(x,remain,rest,mul){if(!x){let len=child.length;for(let z=0;z<remain;z++)child.push(b);group(i+1,rest,mul);child.length=len;return}
for(let z=0;z<=Math.min(remain,Math.floor(rest/x));z++){let len=child.length;if(b>x)for(let u=0;u<z;u++)child.push(b-x);alloc(x-1,remain-z,rest-z*x,mul*choose(remain,z));child.length=len}}
alloc(Math.min(b,left),num,left,weight)}group(0,g-1,1n);return nn}
const c=cs[j].a, target=[...Array(g).fill(1),...c].join(","), m=q-c.length, all=bcLarge(m,g);
const fixed=g%2===0?bcLarge(Math.floor(m/2),g/2):m%2?bcLarge(Math.floor(m/2),(g-1)/2):0n;
if((all-fixed)%2n)throw Error("pair parity");const pairs=(all-fixed)/2n;
for(let rec of repairInc[j]){rec.pairs=0n;if(!pairs||rec.par.join(",")!==target)continue;
if(all!==rec.L||2n*pairs>rec.L)throw Error("pair count");
let w=[...Array(g-1).fill(1),...c],cnt=intersectionCounts(w),nj=Number(cnt.get(j)||0n);
if(nj<1||nj>rec.n)throw Error("shared eligible");
if([...cnt.values()].reduce((a,b)=>a+b,0n)>choose(k-1,g-1))throw Error("intersection count bound");
let joint=S;for(let {j:jj,n:nb} of rec.terms){let shared=Number(cnt.get(jj)||0n);if(shared>nb)throw Error("intersection incidence");let exp=2*nb-shared-(jj===j?1:0);if(exp<0)throw Error("joint exponent");joint=joint*powZ(jj,exp,false)/S}
rec.pairs=pairs;rec.joint=joint;rec.exp=2*rec.n-nj;overlapGroups++;overlapPairs+=pairs;
}
for(let i=0;i+1<rg.length;i++){
let u=rg[i],v=rg[i+1],dt=v-u,prod=S,paired=S,overlap=S,m=means[i],lm=new Map();
for(let {n,L,req,pairs,joint,exp} of repairInc[j]){
if(!m.has(n)){let mean=n===1?S:ceil((power(S-u,BigInt(n),true)-power(S-v,BigInt(n),false))*S,BigInt(n)*dt);if(mean>S)mean=S;m.set(n,mean)}
let chance=ceil(req*m.get(n),S);if(chance>S)chance=S;
prod=prod*power(S-chance,L,false)/S;repairEvals++;
let first=S-chance,second=first*first/S;
if(L>=2n){let n2=2*n-1;if(!lm.has(n2)){let num=power(S-u,BigInt(n2),false)-power(S-v,BigInt(n2),true);lm.set(n2,n2===1?S:(num<=0n?0n:num*S/(BigInt(n2)*dt)))}let direct=S-2n*chance+req*req*lm.get(n2)/(S*S);if(direct>second)second=direct;if(second>S)throw Error('second>1');newEvals++}
paired=paired*power(second,L/2n,false)/S;if(L%2n)paired=paired*first/S;
let special=second;
if(pairs){if(!lm.has(exp)){let num=power(S-u,BigInt(exp),false)-power(S-v,BigInt(exp),true);lm.set(exp,exp===1?S:(num<=0n?0n:num*S/(BigInt(exp)*dt)))}
let d=S-2n*chance+joint*lm.get(exp)/S;if(d>special)special=d;if(special>S)throw Error("overlap above one");overlapEvals++}
overlap=overlap*power(second,L/2n-pairs,false)/S;overlap=overlap*power(special,pairs,false)/S;if(L%2n)overlap=overlap*first/S;
if(!prod&&!paired&&!overlap)break;
}
integral+=dt*prod/S;newIntegral+=dt*(paired>prod?paired:prod)/S;let base=paired>prod?paired:prod;overlapIntegral+=dt*(overlap>base?overlap:base)/S;
}
let survival=integral>prods[j]?integral:prods[j];
let candidate=F*cs[j].m*(z[j]-z[j]*survival/S);
let cost=candidate<unions[j]?candidate:unions[j];
if(cost>oldCost)throw Error("repair worsened");
if(cost<oldCost)repairTypes++;
sharedRepair+=cost;
let newsurv=newIntegral>survival?newIntegral:survival;let nc=F*cs[j].m*(z[j]-z[j]*newsurv/S);if(nc>unions[j])nc=unions[j];if(nc>cost)throw Error('new worse');if(nc<cost)newTypes++;newRepair+=nc;let os=overlapIntegral>newsurv?overlapIntegral:newsurv;let oc=F*cs[j].m*(z[j]-z[j]*os/S);if(oc>unions[j])oc=unions[j];if(oc>nc)throw Error('overlap worse');if(oc<nc)overlapTypes++;overlapRepair+=oc;
}
if(!off&&(total!==BigInt(row.upperNumerator)||union!==BigInt(row.unionNumerator)||den!==BigInt(row.upperDenominator)))throw Error("baseline "+r+","+g);
let previous=prev.results.find(x=>x.r===r&&x.g===g),loc=local.results.find(x=>x.r===r&&x.g===g),rr=cs.map(()=>0);previous.selectedOrder.forEach((j,i)=>rr[j]=i);
let changes=new Map(loc.changes.map(x=>[x.parent.join(","),x.order]));
let surv=cs.map(()=>S),inc=cs.map(()=>[]);
for(let b of ps){let order=changes.get(b.a.join(","));let terms=order?order.map(j=>b.terms.find(t=>t.j===j)):b.terms.slice().sort((a,b)=>rr[a.j]-rr[b.j]);let pref=S;
for(let {j,n,L} of terms){
if(p[j]&&pref){inc[j].push({n,L,pref});if(surv[j]){let tie=ceil((S-powZ(j,n,false))*P,BigInt(n)*p[j]);if(tie>S)tie=S;let request=ceil(pref*tie,S);if(request>S)request=S;surv[j]=surv[j]*power(S-request,L,false)/S}}
pref=ceil(pref*powZ(j,n,true),S)
}}
let saving=surv.reduce((v,x,j)=>v+F*cs[j].m*((S-z[j])*x/S),0n),bound=total-saving;
if(!off&&(saving!==BigInt(loc.savingNumerator)||bound!==BigInt(loc.upperNumerator)))throw Error("pruning baseline");
let sharedSaving=saving,previousSaving=saving,sharedTypes=0,gridEvaluations=0,pairEvaluations=0,improvedTypes=0;
// Shared tie clocks only at q candidates with off=-12,-18,-24; all others remain exact independent.
if([-12,-18,-24].includes(off)){
let grid=[];for(let j=0;j<=20;j++)grid.push(S-S/(2n**BigInt(j)));grid.push(S);
for(let j=0;j<cs.length;j++){
if(!p[j])continue;
function survival(t){let u=S-(S-z[j])*t/S,product=S;let cache=new Map();
for(let {n,L,pref} of inc[j]){if(!cache.has(n))cache.set(n,power(u,BigInt(n-1),true));let req=ceil(pref*cache.get(n),S);if(req>S)req=S;product=product*power(S-req,L,false)/S;gridEvaluations++;if(!product)break}return product}
if(survival(S)<=surv[j])continue;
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
if(integral>surv[j]){let old=F*cs[j].m*((S-z[j])*surv[j]/S),neu=F*cs[j].m*((S-z[j])*integral/S);sharedSaving+=neu-old;sharedTypes++}
}}
let pairedBaseline=total-sharedSaving;let oldBest=sharedRepair-sharedSaving;let pairedBest=newRepair-sharedSaving;let best=overlapRepair-sharedSaving;
results.push({r,g,q,off,upperNumerator:String(best),upperDenominator:String(den),savingNumerator:String(saving),sharedSavingNumerator:String(sharedSaving),sharedTypes,gridEvaluations,pairEvaluations,improvedTypes,previousUpperNumerator:String(total-previousSaving),pairedBaseline:String(pairedBaseline),sharedRepairNumerator:String(sharedRepair),repairGain:String(independentRepair-sharedRepair),repairTypes,repairEvals,oldBest:String(oldBest),newTypes,newEvals,pairedBest:String(pairedBest),overlapTypes,overlapEvals,overlapGroups,overlapPairs:String(overlapPairs),repairNumerator:String(total),unionNumerator:String(union),lower30:String((den-best)*S/den),independentLower30:String((den-bound)*S/den)});
}
return results;
}

// Inputs and invocation documented in the accompanying proof.
