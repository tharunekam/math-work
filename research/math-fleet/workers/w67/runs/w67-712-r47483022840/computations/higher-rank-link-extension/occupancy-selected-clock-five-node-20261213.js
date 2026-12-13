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
let o=ff[a.length]/sym(a),w=words(a,k),gg=groups(a),nn=new Map(),child=[],removed=[],rev=new Map(),j0=map.get(changed.get(a.join(","))||greedy(a,g).join(","));pm+=o*w;
function group(i,left,weight){if(i===gg.length){if(!left){let j=map.get([...child].sort((a,b)=>a-b).join(","));if(j===undefined)throw Error("child");nn.set(j,(nn.get(j)||0n)+weight);if(j===j0){let key=removed.slice().sort((a,b)=>a-b).join(',');rev.set(key,(rev.get(key)||0n)+weight)}profiles++}return}
const [b,num]=gg[i];function alloc(x,remain,rest,mul){if(!x){let len=child.length;for(let z=0;z<remain;z++)child.push(b);group(i+1,rest,mul);child.length=len;return}
for(let z=0;z<=Math.min(remain,Math.floor(rest/x));z++){let len=child.length,rl=removed.length;if(b>x)for(let u=0;u<z;u++)child.push(b-x);else for(let u=0;u<z;u++)removed.push(b);alloc(x-1,remain-z,rest-z*x,mul*choose(remain,z));child.length=len;removed.length=rl}}
alloc(Math.min(b,left),num,left,weight)}
group(0,g,1n);
let terms=[...nn].map(([j,n])=>{if(o*n%cs[j].o)throw Error("incidence");return {j,n:Number(n),L:o*n/cs[j].o}});incidences+=terms.length;for(let n of nn.values())delCount+=n;
let t=terms.findIndex(x=>x.j===j0);if(t<0)throw Error("assigned");ps.push({a,o,w,terms,t,rev});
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
repairInc[j].push({n,L,req,par:a.a,terms:a.terms,o:a.o,rev:a.rev});
unions[j]+=F*a.o*cs[j].w*v;prods[j]=prods[j]*power(S-cond,L,false)/S}
let total=initial;for(let j=0;j<cs.length;j++){let repair=F*cs[j].m*(z[j]-z[j]*prods[j]/S);total+=repair<unions[j]?repair:unions[j]}
let union=initial+unions.reduce((a,b)=>a+b,0n),den=D*S;
let independentRepair=total,sharedRepair=initial,repairTypes=0,repairEvals=0,newRepair=initial,newTypes=0,newEvals=0,overlapRepair=initial,overlapTypes=0,overlapEvals=0,overlapGroups=0,overlapPairs=0n;
let rg=[0n,S];for(let i=1;i<=30;i++){let a=S/(2n**BigInt(i));rg.push(a,S-a)}for(let i=1;i<64;i++)rg.push(S*BigInt(i)/64n);
rg=[...new Set(rg)].sort((a,b)=>a<b?-1:a>b?1:0);
let means=rg.slice(1).map((v,i)=>new Map());
const pairCache=new Map(), intCache=new Map();
function multinomial(m,counts){let out=1n;for(let n of counts){if(n<0||n>m)return 0n;for(let i=1;i<=n;i++)out=out*BigInt(m-i+1)/BigInt(i);m-=n}return out}
function pairTypes(m,empty){
 let key=m+":"+empty.join(",");if(pairCache.has(key))return pairCache.get(key);
 const vals=[0,...new Set(empty)], counts=vals.map(v=>v===0?m-empty.length:empty.filter(x=>x===v).length);
 let result=[],all=multinomial(m,counts.slice(1)),fixed=0n;
 // For a canonical ordered unequal pair a<b, sum over the first split index and
 // all possible numbers of equal positive matched pairs before it.
 for(let a=0;a<vals.length;a++)for(let b=a+1;b<vals.length;b++){
 if(!counts[a]||!counts[b])continue;
 let rest=counts.slice();rest[a]--;rest[b]--;let num=0n;
 for(let i=0;i<Math.floor(m/2);i++){
 function enumerate(v,pos,chosen){
 if(v===vals.length){let z=i-pos;if(z<0||2*z>rest[0])return;
 let suffix=m-2*i-2,tail=rest.slice(1).map((n,j)=>n-2*chosen[j]);
 num+=multinomial(i,chosen)*multinomial(suffix,tail);return;}
 for(let n=0;n<=Math.min(Math.floor(rest[v]/2),i-pos);n++)enumerate(v+1,pos+n,[...chosen,n])
 }
 enumerate(1,0,[]);
 }
 if(num)result.push({a:vals[a],b:vals[b],num});
 }
 let paired=result.reduce((s,x)=>s+x.num,0n);if(2n*paired>all)throw Error("multiset pairing count");
 // Fixed words: equal values within each matched pair, with one free last label if odd.
 const odds=counts.map((n,i)=>n%2?i:-1).filter(i=>i>=0);
 if(odds.length===m%2){let half=counts.map(n=>Math.floor(n/2));fixed=multinomial(Math.floor(m/2),half.slice(1));}
 if(2n*paired+fixed!==all)throw Error("multiset fixed-point identity");
 let ret={all,result};pairCache.set(key,ret);return ret;
}
// Exhaustively compare pair-type counts to actual first-split swaps for all ternary words of length <= 7.
for(let m=0;m<=7;m++){let observed=new Map();
 for(let u=0;u<3**m;u++){let x=u,w=[];for(let i=0;i<m;i++){w.push(x%3);x=Math.floor(x/3)}let a=w.filter(x=>x>0).sort((a,b)=>a-b),key=a.join(",");
 let obs=observed.get(key)||{a,all:0n,pairs:new Map()};obs.all++;
 for(let i=0;i+1<m;i+=2)if(w[i]!==w[i+1]){if(w[i]<w[i+1]){let key=w[i]+","+w[i+1];obs.pairs.set(key,(obs.pairs.get(key)||0n)+1n)}break}
 observed.set(key,obs);}
 for(let obs of observed.values()){let actual=pairTypes(m,obs.a);if(actual.all!==obs.all||actual.result.length!==obs.pairs.size||actual.result.some(x=>x.num!==obs.pairs.get(x.a+","+x.b)))throw Error("multiset explicit check")}
}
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
alloc(Math.min(b,left),num,left,weight)}group(0,w.reduce((s,x)=>s+x,0)-r,1n);return nn}
const c=cs[j].a,m=q-c.length;
for(let rec of repairInc[j]){
 rec.pairs=0n;rec.specials=[];
 let assigned=0n,byDiff=new Map();
 for(let [key,weight] of rec.rev){let empty=key?key.split(",").map(Number):[];
 let inc=rec.o*weight;if(inc%cs[j].o)throw Error("reverse profile divisibility");let L=inc/cs[j].o;
 assigned+=L;let match=pairTypes(m,empty);
 if(L%match.all)throw Error("reverse empty-label orbit divisibility");let multiple=L/match.all;
 for(let {a,b,num} of match.result){let pairkey=a+","+b;let recp=byDiff.get(pairkey)||{a,b,pairs:0n};recp.pairs+=num*multiple;byDiff.set(pairkey,recp);}
 }
 if(assigned!==rec.L)throw Error("reverse profile total");
 for(let {a,b,pairs} of byDiff.values()){
 if(!pairs)continue;let w=rec.par.slice();let index=w.indexOf(b);if(index<0)throw Error("parent larger part");if(a)w[index]=a;else w.splice(index,1);w.sort((a,b)=>a-b);
 let key=w.join(","),cnt=intCache.get(key);if(!cnt){cnt=intersectionCounts(w);intCache.set(key,cnt)}
 let nj=Number(cnt.get(j)||0n);if(nj<1||nj>rec.n)throw Error("shared eligible");
 let joint=S;for(let {j:jj,n:nb} of rec.terms){let shared=Number(cnt.get(jj)||0n);if(shared>nb)throw Error("intersection incidence");let exp=2*nb-shared-(jj===j?1:0);if(exp<0)throw Error("joint exponent");joint=joint*powZ(jj,exp,false)/S}
 rec.pairs+=pairs;rec.specials.push({pairs,joint,exp:2*rec.n-nj});overlapGroups++;overlapPairs+=pairs;
 }
 if(2n*rec.pairs>rec.L)throw Error("overlap pair total");
}
for(let i=0;i+1<rg.length;i++){
let u=rg[i],v=rg[i+1],dt=v-u,prod=S,paired=S,overlap=S,m=means[i],lm=new Map();
for(let {n,L,req,pairs,specials} of repairInc[j]){
if(!m.has(n)){let mean=n===1?S:ceil((power(S-u,BigInt(n),true)-power(S-v,BigInt(n),false))*S,BigInt(n)*dt);if(mean>S)mean=S;m.set(n,mean)}
let chance=ceil(req*m.get(n),S);if(chance>S)chance=S;
prod=prod*power(S-chance,L,false)/S;repairEvals++;
let first=S-chance,second=first*first/S;
if(L>=2n){let n2=2*n-1;if(!lm.has(n2)){let num=power(S-u,BigInt(n2),false)-power(S-v,BigInt(n2),true);lm.set(n2,n2===1?S:(num<=0n?0n:num*S/(BigInt(n2)*dt)))}let direct=S-2n*chance+req*req*lm.get(n2)/(S*S);if(direct>second)second=direct;if(second>S)throw Error('second>1');newEvals++}
paired=paired*power(second,L/2n,false)/S;if(L%2n)paired=paired*first/S;
overlap=overlap*power(second,L/2n-pairs,false)/S;
for(let {pairs:mult,joint,exp} of specials){let special=second;
if(!lm.has(exp)){let num=power(S-u,BigInt(exp),false)-power(S-v,BigInt(exp),true);lm.set(exp,exp===1?S:(num<=0n?0n:num*S/(BigInt(exp)*dt)))}
let d=S-2n*chance+joint*lm.get(exp)/S;if(d>special)special=d;if(special>S)throw Error("overlap above one");overlapEvals++;
overlap=overlap*power(special,mult,false)/S;
}
if(L%2n)overlap=overlap*first/S;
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
let fiveWins=0,fiveEvals=0;let quarterWins=0,quarterEvals=0;let fourNodeWins=0,fourNodeEvals=0;let tripleNodeWins=0,tripleNodeEvals=0;let quadratureWins=0,quadratureEvals=0;let chordWins=0,chordEvaluations=0,splitWins=0,splitEvals=0,splitClassWins=0;let sharedSaving=saving,previousSaving=saving,sharedTypes=0,gridEvaluations=0,pairEvaluations=0,improvedTypes=0;
// Shared tie clocks only at q candidates with off=-12,-18,-24; all others remain exact independent.
if(true){
let grid=[];for(let j=0;j<=20;j++)grid.push(S-S/(2n**BigInt(j)));grid.push(S);grid=grid.flatMap((v,i)=>i+1<grid.length?[v,(v+grid[i+1])/2n]:[v]);
for(let j=0;j<cs.length;j++){
if(!p[j])continue;
function survival(t){let u=S-(S-z[j])*t/S,product=S;let cache=new Map();
for(let {n,L,pref} of inc[j]){if(!cache.has(n))cache.set(n,power(u,BigInt(n-1),true));let req=ceil(pref*cache.get(n),S);if(req>S)req=S;product=product*power(S-req,L,false)/S;gridEvaluations++;if(!product)break}return product}
if(survival(S)<=surv[j])continue;
function intervalSurvival(t0,t1){
let dt=t1-t0,pp=S-z[j],a=S-pp*t0/S,b=S-ceil(pp*t1,S),al=S-ceil(pp*t0,S),bu=S-pp*t1/S,prod=S,paired=S,half0=S,half1=S,nodes=[S,S,S,S],three=[S,S,S,S,S,S],four=[S,S,S,S,S,S,S,S],means=new Map(),lowerMeans=new Map();
const center=(t0+t1)/2n, cuts=[t0,(t0+center)/2n,center,(center+t1)/2n,t1], qnodes=Array(16).fill(S), five=Array(20).fill(S);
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
let bestGroup=power(pair,L/2n,false);if(L%2n)bestGroup=bestGroup*m/S;
if(L>=3n){
function moment(e,up){if(e===0)return S;let n=e+1;let num=up?power(a,BigInt(n),true)-power(b,BigInt(n),false):power(al,BigInt(n),false)-power(bu,BigInt(n),true);if(num<=0n)return 0n;let val=up?ceil(num*S*S,BigInt(n)*pp*dt):num*S*S/(BigInt(n)*pp*dt);return val>S?S:val;}
let e=n-1, p2=pref*pref*moment(2*e,false)/(S*S),p3=ceil(pref**3n*moment(3*e,true),S**3n);
let triple=S-3n*req+3n*p2-p3;let fallback=pair*m/S;if(triple<fallback)triple=fallback;if(triple>S)throw Error("triple >1");
let v=power(triple,L/3n,false);let rem=L%3n;if(rem===1n)v=v*m/S;if(rem===2n)v=v*pair/S;if(v>bestGroup)bestGroup=v;
if(L>=4n){let p4=pref**4n*moment(4*e,false)/(S**4n);let quad=S-4n*req+6n*p2-4n*p3+p4;let fb=pair*pair/S;if(quad<fb)quad=fb;if(quad>S)throw Error("quad >1");let w=power(quad,L/4n,false);let rr=L%4n;if(rr===1n)w=w*m/S;if(rr===2n)w=w*pair/S;if(rr===3n)w=w*triple/S;if(w>bestGroup)bestGroup=w;}}
// Concavity chord on the common selected-clock cell; all L factors integrated at once.
if(L>=2n){
 let f0=S-ceil(pref*power(a,BigInt(n-1),true),S);
 let f1=S-ceil(pref*power(bu,BigInt(n-1),true),S);
 if(f0<0n||f1<f0||f1>S)throw Error("bad chord");
 if(f1>f0){
  let num=power(f1,L+1n,false)-power(f0,L+1n,true);
  let chord=num>0n?num*S/((L+1n)*(f1-f0)):0n;
  if(chord>S)throw Error("chord >1");
  if(chord>bestGroup){bestGroup=chord;chordWins++;}
  chordEvaluations++;
 }
}
// Simultaneous common two-cell subdivision: positive association within each half.
let mid=(t0+t1)/2n, x=S-ceil(pref*power(a,BigInt(n-1),true),S),
    y=S-ceil(pref*power(S-pp*mid/S,BigInt(n-1),true),S),
    z1=S-ceil(pref*power(bu,BigInt(n-1),true),S);
function chordLo(x,y,L){if(y===x)return power(x,L,false);
 if(y<x)throw Error("split endpoints");
 let num=power(y,L+1n,false)-power(x,L+1n,true);
 return num>0n?num*S/((L+1n)*(y-x)):0n;}
let h0=chordLo(x,y,L),h1=chordLo(y,z1,L);
let weighted=((mid-t0)*h0+(t1-mid)*h1)/dt;
if(weighted>bestGroup){bestGroup=weighted;splitClassWins++;}
half0=half0*h0/S;half1=half1*h1/S;splitEvals++;
for(let [i,l,h] of [[0,x,y],[2,y,z1]]){nodes[i]=nodes[i]*power((11n*l+3n*h)/14n,L,false)/S;nodes[i+1]=nodes[i+1]*power((3n*l+11n*h)/14n,L,false)/S;quadratureEvals+=2;}
for(let [i,l,h] of [[0,x,y],[3,y,z1]]){for(let [j,num] of [[0,7n],[1,31n],[2,55n]]){three[i+j]=three[i+j]*power(((62n-num)*l+num*h)/62n,L,false)/S;tripleNodeEvals++;}}
for(let [i,l,h] of [[0,x,y],[4,y,z1]]){for(let [j,num] of [[0,15n],[1,61n],[2,105n],[3,151n]]){four[i+j]=four[i+j]*power(((166n-num)*l+num*h)/166n,L,false)/S;fourNodeEvals++;}}
let vals=cuts.map(t=>S-ceil(pref*power(S-pp*t/S,BigInt(n-1),true),S));
for(let c=0;c<4;c++) if(cuts[c+1]>cuts[c]) for(let [h,num] of [[0,15n],[1,61n],[2,105n],[3,151n]]){let v=((166n-num)*vals[c]+num*vals[c+1])/166n;qnodes[4*c+h]=qnodes[4*c+h]*power(v,L,false)/S;quarterEvals++;}
for(let c=0;c<4;c++) if(cuts[c+1]>cuts[c]) for(let [h,num] of [[0,1n],[1,4n],[2,6n],[3,8n],[4,11n]]){let v=((12n-num)*vals[c]+num*vals[c+1])/12n;five[5*c+h]=five[5*c+h]*power(v,L,false)/S;fiveEvals++;}
paired=paired*bestGroup/S;
if(!prod&&!paired&&!half0&&!half1&&nodes.every(x=>!x)&&three.every(x=>!x)&&four.every(x=>!x)&&qnodes.every((v,i)=>cuts[Math.floor(i/4)]===cuts[Math.floor(i/4)+1]||!v)&&five.every((v,i)=>cuts[Math.floor(i/5)]===cuts[Math.floor(i/5)+1]||!v))break;
}
let midpoint=(t0+t1)/2n, quad=((midpoint-t0)*(nodes[0]+nodes[1])+(t1-midpoint)*(nodes[2]+nodes[3]))/(2n*dt), joint=((midpoint-t0)*half0+(t1-midpoint)*half1)/dt;if(joint>paired){paired=joint;splitWins++;}if(quad>paired){paired=quad;quadratureWins++;}let w3=i=>961n*(three[i]+three[i+2])+1534n*three[i+1];let quad3=((midpoint-t0)*w3(0)+(t1-midpoint)*w3(3))/(3456n*dt);if(quad3>paired){paired=quad3;tripleNodeWins++;}let w4=i=>5437n*(four[i]+four[i+3])+6983n*(four[i+1]+four[i+2]);let quad4=((midpoint-t0)*w4(0)+(t1-midpoint)*w4(4))/(24840n*dt);if(quad4>paired){paired=quad4;fourNodeWins++;}let qsum=0n;for(let c=0;c<4;c++){let i=4*c; qsum+=(cuts[c+1]-cuts[c])*(5437n*(qnodes[i]+qnodes[i+3])+6983n*(qnodes[i+1]+qnodes[i+2]));}let quarter=qsum/(24840n*dt);if(quarter>paired){paired=quarter;quarterWins++;}let fsum=0n;for(let c=0;c<4;c++){let i=5*c;fsum+=(cuts[c+1]-cuts[c])*(352n*(five[i]+five[i+4])+425n*(five[i+1]+five[i+3])+196n*five[i+2]);}let fiveavg=fsum/(1750n*dt);if(fiveavg>paired){paired=fiveavg;fiveWins++;}return [prod,paired];
}
let integral=0n,oldIntegral=0n;for(let i=0;i+1<grid.length;i++){
let dt=grid[i+1]-grid[i],left=survival(grid[i]),[avg,pair]=intervalSurvival(grid[i],grid[i+1]);let base=avg>left?avg:left;oldIntegral+=dt*base/S;integral+=dt*(pair>base?pair:base)/S;
}
if(oldIntegral>surv[j])previousSaving+=F*cs[j].m*((S-z[j])*oldIntegral/S)-F*cs[j].m*((S-z[j])*surv[j]/S);
if(integral>(oldIntegral>surv[j]?oldIntegral:surv[j]))improvedTypes++;
if(integral>surv[j]){let old=F*cs[j].m*((S-z[j])*surv[j]/S),neu=F*cs[j].m*((S-z[j])*integral/S);sharedSaving+=neu-old;sharedTypes++}
}}
let pairedBaseline=total-sharedSaving;let oldBest=sharedRepair-sharedSaving;let pairedBest=newRepair-sharedSaving;let best=overlapRepair-sharedSaving;
results.push({r,g,q,off,upperNumerator:String(best),upperDenominator:String(den),savingNumerator:String(saving),sharedSavingNumerator:String(sharedSaving),sharedTypes,gridEvaluations,pairEvaluations,improvedTypes,chordWins,chordEvaluations,splitWins,splitEvals,splitClassWins,quadratureWins,quadratureEvals,tripleNodeWins,tripleNodeEvals,fourNodeWins,fourNodeEvals,quarterWins,quarterEvals,fiveWins,fiveEvals,previousUpperNumerator:String(total-previousSaving),pairedBaseline:String(pairedBaseline),sharedRepairNumerator:String(sharedRepair),repairGain:String(independentRepair-sharedRepair),repairTypes,repairEvals,oldBest:String(oldBest),newTypes,newEvals,pairedBest:String(pairedBest),overlapTypes,overlapEvals,overlapGroups,overlapPairs:String(overlapPairs),repairNumerator:String(total),unionNumerator:String(union),lower30:String((den-best)*S/den),independentLower30:String((den-bound)*S/den)});
}
return results;
}

// Inputs and invocation documented in the accompanying proof.

function chordRegression(){let geometric=0,concavity=0;for(let a=0n;a<=12n;a++)for(let b=a+1n;b<=12n;b++)for(let L=1n;L<=20n;L++){let sum=0n;for(let i=0n;i<=L;i++)sum+=a**i*b**(L-i);if((b-a)*sum!==b**(L+1n)-a**(L+1n))throw Error("chord geometric");geometric++;}
for(let a=0n;a<=12n;a++)for(let b=a;b<=12n;b++)for(let e=0n;e<=12n;e++)for(let i=0n;i<=10n;i++){if((10n*a+i*(b-a))**e>10n**(e===0n?0n:e-1n)*((10n-i)*a**e+i*b**e)&&e!==0n)throw Error("convex monomial");concavity++;}return {geometric,concavity};}

function threeNodeRegression(){let count=0;for(let j=1n;j<=201n;j++){if(1922n*12n**(2n*j)*4n**j*(2n*j+1n)>3456n*31n**(2n*j))throw Error("moment");if(1922n*12n**(2n*j)*7n**(2n*j)<3456n*31n**(2n*j)*2n**(2n*j))throw Error("dominance");count++;}return count;}

function fourNodeRegression(){let count=0;for(let j=1n;j<=201n;j++){let num=184n*121n**j+167n*4n**j,den=351n*196n**j;if(num*(2n*j+1n)>den||num*1728n*961n**j<den*961n*576n**j)throw Error("moment");count++}return count;}

function fiveNodeRegression(){let checks=0;for(let j=1n;j<=201n;j++){let N=425n*4n**j+352n*25n**j,D=875n*36n**j;let O=5437n*4624n**j+6983n*484n**j,E=12420n*6889n**j;if(N*(2n*j+1n)>D||N*E<O*D)throw Error("moment");checks++;}return checks;}
