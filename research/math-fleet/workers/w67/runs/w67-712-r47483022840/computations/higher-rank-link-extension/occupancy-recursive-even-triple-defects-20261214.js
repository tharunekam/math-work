function replay(rows,hs){
 const S=10n**65n,T=10n**50n,fac=n=>{let z=1n;for(let i=2;i<=n;i++)z*=BigInt(i);return z},C=(n,k)=>k<0||k>n?0n:fac(n)/fac(k)/fac(n-k);
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[1],a[1]-b[0]],mul=(a,n)=>n>=0n?[a[0]*n,a[1]*n]:[a[1]*n,a[0]*n],sum=xs=>xs.reduce(add,[0n,0n]),min=(a,b)=>a<b?a:b;
 const key=x=>x.filter(Boolean).sort((a,b)=>b-a).join(",");
 function parts(n,m=n){if(!n)return [[]];let a=[];for(let i=1;i<=Math.min(n,m);i++)for(let p of parts(n-i,i))a.push([i,...p]);return a}
 function subsets(q,k){let a=[];function rec(i,x){if(x.length===k){a.push(x);return}for(let j=i;j<q;j++)rec(j+1,[...x,j])}rec(0,[]);return a}
 const mask=x=>x.reduce((z,i)=>z|(1<<i),0);
 function I(rate,es){let pol=new Map([[0n,1n]]);for(let e of es){let p=new Map(pol);for(let [v,c] of pol)p.set(v+e,(p.get(v+e)||0n)-c);pol=p}let lo=0n,hi=0n;for(let [v,c] of pol){if(!c)continue;let n=c*rate*S,d=rate+v,z=n/d,rem=n%d;lo+=z-(rem<0n?1n:0n);hi+=z+(rem>0n?1n:0n)}if(lo>S||hi<0n)throw Error("probability");return [lo<0n?0n:lo,hi>S?S:hi]}
 function stats(q,H){
 let marked=new Set(H.map(mask)),pairs=subsets(q,2),d=new Map(pairs.map(e=>[mask(e),0]));if(marked.size!==H.length)throw Error("duplicates");
 for(let h of H)for(let i of h){let k=mask(h.filter(j=>j!==i));d.set(k,d.get(k)+1)}
 let ns=[0,0,0,0],bs=[0,0,0,0,0],U=0,D=0,u=Array(q).fill(0),e=Array(q).fill(0);
 for(let p of pairs){let v=d.get(mask(p));if(!v){U++;for(let i of p)u[i]++}else{D+=v-1;for(let i of p)e[i]+=v-1}}
 for(let x of subsets(q,3))if(!marked.has(mask(x)))ns[x.filter(i=>d.get(mask(x.filter(j=>j!==i)))>0).length]++;
 for(let x of subsets(q,4))bs[x.filter(i=>marked.has(mask(x.filter(j=>j!==i)))).length]++;
 let W=u.reduce((s,v)=>s+v*(v-1)/2,0),P=Array.from(d.values()).reduce((s,v)=>s+v*(v-1)/2,0),L=bs[3]+4*bs[4],E0=U+D-q/2;
 if(u.some((v,i)=>(v+e[i])%2!==1)||E0<0||W>(q-2)*U||2*(P-D)>(q-3)*E0||2*L>(q-2)*E0)throw Error("parity cap");
 if(E0===0&&(W||P!==D||L))throw Error("zero defect");
 if(E0===1&&(W>3||P!==D||L>1||bs[4]))throw Error("one defect");
 if(P!==bs[2]+3*bs[3]+6*bs[4]||3*H.length!==q*(q-1)/2-U+D)throw Error("incidence");
 return {U,D,E0,W,P,L,ns,bs,u,e,m:H.length};
 }
 let checks=0;for(let q of [4,6]){let all=subsets(q,3),limit=q===4?1<<all.length:4096;for(let b=0;b<limit;b++){let z=q===4?b:((b*2654435761)>>>0)&((1<<all.length)-1);stats(q,all.filter((_,i)=>z&(1<<i)));checks++}}
 let results=[];
 for(let row of rows){
 const r=row.r,q=r+3,missing=new Set([`${r-1},1`,row.extra]),H=hs[q],st=stats(q,H);
 function factors(x){let k=key(x),occ=[],abs=[];for(let i=0;i<=x.length;i++){let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let cs=y.map((_,j)=>key(y.map((v,l)=>v-(l===j?1:0))));if(cs.some(z=>missing.has(z)))continue;let j=cs.indexOf(k);if(j<0)throw Error("child");cs.splice(j,1);if(i===x.length)abs=Array(q-x.length).fill(cs);else occ.push(cs)}return {k,occ,abs}}
 const F=factors(Array(r).fill(1)),G=factors([2,...Array(r-2).fill(1)]);
 if(F.abs.length!==3||G.abs.length!==4)throw Error("factors");
 let other=[];for(const x of parts(r)){let k=key(x);if(x.length===1||x.length>=r-1||missing.has(k))continue;let counts={};for(let v of x)counts[v]=(counts[v]||0)+1;let mass=fac(q)/fac(q-x.length)/Object.values(counts).reduce((z,v)=>z*fac(v),1n)*fac(r)/x.reduce((z,v)=>z*fac(v),1n);other.push({y:factors(x),mass})}
 function calc(rs){const int=(y,j)=>I(rs[y.k],y.occ.concat(y.abs.slice(j)).map(cs=>cs.reduce((z,k)=>{if(!rs[k])throw Error(k);return z+rs[k]},0n)));
 let f=Array.from({length:4},(_,j)=>int(F,j)),g=Array.from({length:5},(_,j)=>int(G,j));
 let z=sum([...f.map((x,j)=>mul(x,fac(r)*BigInt(st.ns[j]))),...g.map((x,j)=>mul(x,fac(r)*BigInt(r-1)/2n*BigInt(st.bs[j]))),...other.map(x=>mul(int(x.y,0),x.mass))]);
 let A1=sub(f[3],f[2]),A2=sum([f[3],mul(f[2],-2n),f[1]]),A3=sum([f[3],mul(f[2],-3n),mul(f[1],3n),mul(f[0],-1n)]);
 let B=sub(g[1],g[0]),a2=sum([g[2],mul(g[1],-2n),g[0]]),a3=sum([g[3],mul(g[2],-3n),mul(g[1],3n),mul(g[0],-1n)]),a4=sum([g[4],mul(g[3],-4n),mul(g[2],6n),mul(g[1],-4n),g[0]]);
 let M2=add(mul(f[3],-2n),mul(B,BigInt((r-1)*(q-3)))),X=add(mul(M2,4n),mul(A1,24n*BigInt(q-2))),Y=sub(mul(M2,-4n),mul(a2,12n*BigInt(r-1)));
 let Z=add(mul(a2,6n*BigInt((r-1)*(q-3))),mul(add(mul(a3,4n),a4),3n*BigInt((r-1)*(q-2))/2n));
 return {z,X,Y,Z,A1,A2,A3,a2,a3,a4};
 }
 function verify(p){let {X,Y,Z,A1,A2,A3,a2,a3,a4}=p,Wc=mul(A2,24n),tri=mul(a3,12n*BigInt(r-1));if([A1,A2,A3,a2,a3,a4].some(x=>x[0]<0n))throw Error("coefficient signs");
 let candidateCost=sub(mul(Y,BigInt(st.E0)),mul(tri,BigInt(st.L)));
 if(st.U!==0||st.P!==st.D||st.bs[4]||st.E0!==(q===12?0:1)||st.L!==(q===12?0:1))throw Error("candidate shape");
 let cases=0,strict=0,tied=0,fail=0,gap=null;
 for(let m=0;m<=Number(C(q,3));m++)for(let U=0;U<=Number(C(q,2));U++){let D=3*m-Number(C(q,2))+U,E0=U+D-q/2;if(D<0||E0<0||D>Number(C(q,2))*(q-3))continue;cases++;
 let w=min(BigInt((q-2)*U),C(U,2)),loss=add(mul(sub(X,Y),BigInt(U)),mul(Y,BigInt(E0)));
 if(E0===0){}else if(E0===1){loss=sub(loss,mul(Wc,min(w,3n)));loss=sub(loss,tri)}else{loss=sub(loss,mul(Wc,w));loss=sub(loss,mul(Z,BigInt(E0)))}
 if(U===st.U&&D===st.D){tied++;continue}
 let diff=sub(loss,candidateCost);if(diff[0]>0n){strict++;if(gap===null||diff[0]<gap)gap=diff[0]}else fail++;
 }
 return {cases,strict,tied,fail,minimumGap24:gap?.toString(),X:X.map(String),Y:Y.map(String),Z:Z.map(String),candidateCost:candidateCost.map(String)};
 }
 const den=BigInt(q)**BigInt(r)-BigInt(q),floor=z=>String(z[0]*T/(S*den)),ceil=z=>String((z[1]*T+S*den-1n)/(S*den));
 let rs=Object.fromEntries(Object.entries(row.rates).map(([k,v])=>[k,BigInt(v)*10000n])),first=calc(rs),initial=verify(first),best=first,tested=0,accepted=0;
 if(initial.fail)throw Error("initial envelope");
 for(let sweep=0;sweep<2;sweep++)for(let k of Object.keys(rs)){let cur=rs[k],winner=cur;for(let [a,b] of [[4n,5n],[5n,4n],[2n,3n],[3n,2n]]){let v=cur*a/b;if(v===0n||v===cur)continue;rs[k]=v;let trial=calc(rs);tested++;if(trial.z[0]>best.z[1]){winner=v;best=trial;accepted++}}rs[k]=winner}
 let final=calc(rs),end=verify(final);if(final.z[0]!==best.z[0]||BigInt(floor(final.z))<=BigInt(ceil(first.z)))throw Error("refinement");
 results.push({r,q,H,stats:st,initialLower:floor(first.z),initialUpper:ceil(first.z),initial,lower:floor(final.z),upper:ceil(final.z),end,tested,accepted,previousGraphUpper:row.upper,rates:Object.fromEntries(Object.entries(rs).map(([k,v])=>[k,String(v)]))});
 }
 return {root_status:"IN_PROGRESS",checks,results};
}
const rows=[{"r":5,"q":7,"graph":[6,3,0,0],"extra":"3,2","configs":6,"tested":32,"accepted":4,"baseFloor":"52121500473784850875812114105568369329707036572980","baseCeil":"52121500473784850875812114105568369329707036572981","lower":"52572558973368774178692111172114453437651641931396","upper":"52572558973368774178692111172114453437651641931397","rates":{"1,1,1,1,1":"1","2,1,1,1":"12","2,2,1":"36","3,1,1":"36"}},{"r":7,"q":9,"graph":[8,4,0,0],"extra":"3,2,2","configs":14,"tested":96,"accepted":9,"baseFloor":"58098846046801845411840441192714887359015524161471","baseCeil":"58098846046801845411840441192714887359015524161472","lower":"58361901039097434433605478571511227844921880796499","upper":"58361901039097434433605478571511227844921880796500","rates":{"1,1,1,1,1,1,1":"78125","2,1,1,1,1,1":"600000","2,2,1,1,1":"1152000","2,2,2,1":"3317760","3,1,1,1,1":"1440000","3,2,1,1":"2764800","3,3,1":"9953280","4,1,1,1":"3456000","4,2,1":"9953280","4,3":"63700992","5,1,1":"8294400","5,2":"63700992"}},{"r":9,"q":11,"graph":[11,6,1,0],"extra":"3,2,2,2","configs":29,"tested":216,"accepted":20,"baseFloor":"62809707867890863103364687087946926327077168426161","baseCeil":"62809707867890863103364687087946926327077168426162","lower":"62853105789820438178796180706490339222565932881790","upper":"62853105789820438178796180706490339222565932881791","rates":{"1,1,1,1,1,1,1,1,1":"1953125","2,1,1,1,1,1,1,1":"15000000","2,2,1,1,1,1,1":"28800000","2,2,2,1,1,1":"55296000","2,2,2,2,1":"159252480","3,1,1,1,1,1,1":"36000000","3,2,1,1,1,1":"69120000","3,2,2,1,1":"132710400","3,3,1,1,1":"165888000","3,3,2,1":"318504960","3,3,3":"3057647616","4,1,1,1,1,1":"86400000","4,2,1,1,1":"165888000","4,2,2,1":"477757440","4,3,1,1":"398131200","4,3,2":"3057647616","4,4,1":"1433272320","5,1,1,1,1":"207360000","5,2,1,1":"398131200","5,2,2":"3057647616","5,3,1":"1433272320","5,4":"9172942848","6,1,1,1":"497664000","6,2,1":"1433272320","6,3":"9172942848","7,1,1":"1791590400","7,2":"9172942848"}}];
const hs={"8":[[0,1,2],[0,1,3],[0,2,3],[0,4,5],[0,6,7],[1,4,5],[1,6,7],[2,4,6],[2,5,7],[3,4,7],[3,5,6]],"10":[[0,1,2],[0,1,3],[0,2,3],[0,4,8],[0,5,6],[0,7,9],[1,4,9],[1,5,7],[1,6,8],[2,4,5],[2,6,7],[2,8,9],[3,4,5],[3,6,9],[3,7,8],[4,6,7],[5,8,9]],"12":[[0,1,2],[0,1,3],[0,4,8],[0,5,9],[0,6,11],[0,7,10],[1,4,5],[1,6,9],[1,7,11],[1,8,10],[2,3,7],[2,3,9],[2,4,5],[2,6,8],[2,10,11],[3,4,11],[3,5,8],[3,6,10],[4,6,7],[4,9,10],[5,6,7],[5,10,11],[7,8,9],[8,9,11]]};
console.log(JSON.stringify(replay(rows,hs),null,2));
