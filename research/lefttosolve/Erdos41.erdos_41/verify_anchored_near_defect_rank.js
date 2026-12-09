// Exact regression for AnchoredNearDefectRank.md. Run with node.
function verify(){
 const out={donors:0,tripleLabels:0,pairDifferenceChecks:0,properRecords:0,overlapChecks:0,siteChecks:0,binChecks:0,twelveTrades:0,rankChecks:0,quotientChecks:0,smallPrimeReductions:0,tensorChecks:0,explicitOccupancyChecks:0,nonvacuousTensor:0,crossAnchorTrades:0,crossRankChecks:0,compositeMarkChecks:0};
 const assert=(x,m)=>{if(!x)throw Error(m)};
 let seed=1234567;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 function donor(p){let b=3*p;return Array.from({length:p},(_,t)=>t+b*(t*t%p)+b*b*(t*t*t%p)).sort((a,b)=>a-b)}
 function labels(a,h,repeat){let R=[];function gen(ix,start,sum){if(ix.length===h){R.push({v:sum,ix,mask:ix.reduce((m,i)=>m|(1<<i),0)});return}for(let i=start;i<a.length;i++)gen([...ix,i],repeat?i:i+1,sum+a[i])}gen([],0,0);R.sort((a,b)=>a.v-b.v);assert(new Set(R.map(x=>x.v)).size===R.length,"not B3 labels");return R}
 function diffs(L,H){let m=new Map();for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){let d=L[j].v-L[i].v;if(d>H)break;if(!m.has(d))m.set(d,[]);m.get(d).push({p:L[j],q:L[i],mask:L[j].mask|L[i].mask,proper:(L[j].mask&L[i].mask)===0})}return m}
 function cvec(rec,n){let x=Array(n).fill(0);for(let i of rec.p.ix)x[i]++;for(let i of rec.q.ix)x[i]--;return x}
 const minus=(x,y)=>x.map((v,i)=>v-y[i]);
 const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0);
 function mkRank(p,d){let b=Array(d).fill(null);let rank=0;const norm=x=>((x%p)+p)%p;return {add(x){x=x.map(norm);for(let j=0;j<d;j++){if(!x[j])continue;if(b[j]){let q=x[j];for(let k=j;k<d;k++)x[k]=norm(x[k]-q*b[j][k]);}else{let inv=1;while(norm(inv*x[j])!==1)inv++;for(let k=j;k<d;k++)x[k]=norm(x[k]*inv);b[j]=x;rank++;return true}}return false},get rank(){return rank}}}
 function project(c,V){return V[0].map((_,j)=>c.reduce((s,v,i)=>s+v*V[i][j],0))}
 function binCount(T,H,L){let m=new Map();let low=T[0]?.v??0;for(let x of T){let q=Math.floor((x.v-low)/(H+1));m.set(q,(m.get(q)||0)+1)}let B=Math.ceil((3*L+1)/(H+1));let sum=Array.from(m.values()).reduce((s,v)=>s+v*(v-1)/2,0);assert(2*B*sum>=T.length*T.length-B*T.length,"bin Cauchy");return {B,sum}}
 function allRows(a,H){let T=labels(a,3,true);let d=diffs(T,H);return Array.from(d.values()).flatMap(L=>L.map(r=>cvec(r,a.length)))}
 function testRank(a,H,trade,near){let n=a.length,span=a[n-1]-a[0],B=Math.ceil((3*span+1)/(H+1));let Vs=[Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j))),Array.from({length:n},()=>Array.from({length:Math.min(n,5)},()=>rnd(7)-3))];for(let V of Vs)for(let p of [2,3,5,7,101]){
   let d=V[0].length;let rank=mkRank(p,d);for(let x of trade)rank.add(project(x,V));let r=rank.rank;let I=[];for(let i=0;i<n;i++)if(rank.add(V[i]))I.push(i);let k=I.length;assert(k===rank.rank-r,"rank deficit");assert(k<=2||k**3<=54*B||k**4<=23328*B*H,"trade deficit");out.rankChecks++;
   let t=I.map(i=>a[i]);let T=labels(t,3,false),M=diffs(T,H);for(let [d,rs] of M){assert(rs.length<=8*k*k,"independent coordinate occupancy");let P=rs.filter(x=>x.proper);for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)assert((P[i].mask&P[j].mask)!==0,"independent coordinates contain exact trade");out.quotientChecks++}
   let R=mkRank(p,V[0].length);for(let x of near)R.add(project(x,V));let J=[];for(let i=0;i<n;i++)if(R.add(V[i]))J.push(i);let W=labels(J.map(i=>a[i]),3,true);for(let i=1;i<W.length;i++)assert(W[i].v-W[i-1].v>H,"all near rank quotient");assert(J.length*(J.length+1)*(J.length+2)<=6*B,"all rank deficit");
 }
 }
 let rows=[[0,1],[0,1,4],[0,1,4,16],[0,3,12,48,192],...([5,7,11,13,17].map(donor))];let ds=[];
 for(let a of rows){let n=a.length,L=a[n-1]-a[0],T=labels(a,3,false),Trep=labels(a,3,true);out.donors++;out.tripleLabels+=Trep.length;let maxH=Math.min(5000,3*L+1);let pm=diffs(labels(a,2,false),maxH);for(let [d,r] of pm){assert(r.length<=2*n,"pair bound");let seen=new Set();for(let z of r.filter(x=>x.proper))for(let i of z.p.ix){assert(!seen.has(i),"positive pair site repeated");seen.add(i)}out.pairDifferenceChecks++}
 let D=diffs(T,maxH);ds.push({a,T,D});for(let [d,r] of D){let bad=r.filter(x=>!x.proper).length;assert(bad<=2*n*n,"nonproper bound");out.overlapChecks++;let inc=Array(n).fill(0);for(let z of r){for(let i=0;i<n;i++)if(z.mask&(1<<i))inc[i]++;if(z.proper)out.properRecords++}for(let x of inc){assert(x<=n*n,"incidence bound");out.siteChecks++}let used=0,count=0;for(let z of r.filter(x=>x.proper))if(!(used&z.mask)){used|=z.mask;count++}assert(6*n*n*count>=r.length-bad,"greedy packing")}
 let Hs=[...new Set([1,Math.min(20,maxH),Math.min(250,maxH),maxH])];for(let H of Hs){let trades=[],nb=0;for(let [d,rs] of D){if(d>H)continue;nb+=rs.length;let P=rs.filter(x=>x.proper);for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)if(!(P[i].mask&P[j].mask)){let c=minus(cvec(P[i],n),cvec(P[j],n));assert(c.filter(x=>x!==0).length===12&&c.every(x=>Math.abs(x)<=1)&&dot(c,a)===0,"trade");trades.push(c);out.twelveTrades++}}
 let {sum}=binCount(T,H,L);assert(nb>=sum,"bins included");out.binChecks++;
 let near=allRows(a,H);for(let c of near){for(let p of [2,3])if(c.some(x=>x)&&c.every(x=>x%p===0)){let d=c.map(x=>x/p);assert(d.some(x=>x%p!==0)&&dot(d,a)>0&&dot(d,a)<=H,"reduced word");assert(near.some(x=>x.every((v,i)=>v===d[i])),"reduced row present");out.smallPrimeReductions++}}
 testRank(a,H,trades,near);
 }
 }
 function tensor(sets,H,explicit){let ell=sets.map(x=>x.length),Q=sets.map(x=>Math.max(...x)-Math.min(...x)+1);let rs=sets.map(s=>{let S=new Set(s);return Array.from({length:H},(_,d)=>s.filter(x=>S.has(x+d)).length)});const prod=x=>x.reduce((s,v)=>s*BigInt(v),1n);let T=prod(ell),B=prod(Q.map(x=>x+H-1));let lhs=BigInt(H)*T;for(let d=1;d<H;d++)lhs+=2n*BigInt(H-d)*prod(rs.map(x=>x[d]));assert(lhs*B>=BigInt(H)**2n*T*T,"tensor Cauchy");out.tensorChecks++;
 if(BigInt(H)*T>=2n*B){assert(rs[0].slice(1).some((_,i)=>2n*B*prod(rs.map(x=>x[i+1]))>=T*T),"common offset threshold");out.nonvacuousTensor++}
 if(explicit){let occ=new Map();function tuples(j,arr){if(j===sets.length){for(let t=0;t<H;t++){let key=arr.map(x=>x+t).join(",");occ.set(key,(occ.get(key)||0)+1)}return}for(let x of sets[j])tuples(j+1,[...arr,x])}tuples(0,[]);let sq=Array.from(occ.values()).reduce((s,v)=>s+BigInt(v*v),0n);assert(sq===lhs,"explicit tensor identity");out.explicitOccupancyChecks++}
 }
 for(let i=0;i<70;i++){let sets=Array.from({length:2+rnd(2)},()=>{let n=3+rnd(8),s=new Set();while(s.size<n)s.add(rnd(15));return [...s]});tensor(sets,2+rnd(16),true)}
 for(let i=0;i<15;i++)tensor([Array.from({length:30+i},(_,k)=>k),Array.from({length:40+i},(_,k)=>k)],8,true)
 let eligible=ds.filter(d=>d.T.length>=10);for(let i=0;i<eligible.length;i++)for(let j=i+1;j<eligible.length;j++){let a=eligible[i],b=eligible[j];for(let H of [5,20,100,500])tensor([a.T.map(x=>x.v),b.T.map(x=>x.v)],H,false);
 let n=a.a.length,m=b.a.length;let ext=[],internal=[];for(let [d,rs] of a.D){let P=rs.filter(r=>r.proper),Q=b.D.get(d)?.filter(r=>r.proper)||[];if(!P.length||!Q.length)continue;let u=cvec(Q[0],m);let c=P.map(r=>cvec(r,n));for(let x of c){let w=[...x,...u.map(v=>-v)];assert(dot(w,[...a.a,...b.a.map(v=>v+1000000)])===0,"anchor relation");ext.push(w);out.crossAnchorTrades++}for(let l=0;l<P.length;l++)for(let k=l+1;k<P.length;k++)if(!(P[l].mask&P[k].mask))internal.push([...minus(c[l],c[k]),...Array(m).fill(0)])}
 for(let p of [2,3,5,7,101]){let r=mkRank(p,n+m);for(let x of ext)r.add(x);let R=r.rank;for(let x of internal)assert(!r.add(x),"anchor span");assert(R===r.rank,"anchor rank");out.crossRankChecks++}
 }
 // Finite composite-modulus generator example: the rank bound must work in small primes as well.
 for(let m of [4,6,8,9,12])for(let d of [2,3,4,6]){let cnt=0;for(let x=0;x<m;x++)for(let y=0;y<m;y++)if((d*x)%m===0)cnt++;let gcd=(a,b)=>b?gcd(b,a%b):a;assert(cnt===m*gcd(m,d),"Smith mark count");out.compositeMarkChecks++}
 return out;
}
console.log(JSON.stringify(verify(),null,2));
