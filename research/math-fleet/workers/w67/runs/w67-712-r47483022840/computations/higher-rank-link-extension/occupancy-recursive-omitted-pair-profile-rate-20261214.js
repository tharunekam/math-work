function replay(){
const S=10n**65n, T=10n**50n;
const fac=n=>{let t=1n;for(let i=2;i<=n;i++)t*=BigInt(i);return t};
const c2=n=>n*(n-1n)/2n,c3=n=>n*(n-1n)*(n-2n)/6n;
function parts(n,max=n){if(!n)return [[]];let a=[];for(let i=1;i<=Math.min(max,n);i++)for(const p of parts(n-i,i))a.push([i,...p]);return a}
const key=x=>x.filter(v=>v>0).sort((a,b)=>b-a).join(",");
function count(q,x){let d=1n,c={};for(let v of x)c[v]=(c[v]||0)+1;for(let v of Object.values(c))d*=fac(v);return fac(q)/fac(q-x.length)/d}
function integral(rate,es){let pol=new Map([[0n,1n]]);for(let e of es){let p=new Map(pol);for(let [v,c] of pol)p.set(v+e,(p.get(v+e)||0n)-c);pol=p}let lo=0n,hi=0n;for(let [v,c] of pol){if(!c)continue;let n=c*rate*S,d=rate+v,t=n/d,rem=n%d;lo+=t-(rem<0n?1n:0n);hi+=t+(rem>0n?1n:0n)}if(hi<0n||lo>S)throw Error("probability");return [lo<0n?0n:lo,hi>S?S:hi]}
function setup(r,p,d,a,b,extra,graph){
 const q=r+2,ps=parts(r),missing=new Set([`${r-1},1`,extra]),rates={};
 let configs=[];
 for(let x of ps){let k=key(x),h=x.filter(v=>v===1).length;if(x.length===1||missing.has(k))continue;rates[k]=BigInt(p)**BigInt(x.length)*BigInt(d)**BigInt(r-x.length)*BigInt(a)**BigInt(h)*BigInt(b)**BigInt(r-h);
 let occ=[],abs=[];for(let i=0;i<=x.length;i++){let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let cs=y.map((_,j)=>key(y.map((v,l)=>v-(l===j?1:0))));if(cs.some(z=>missing.has(z)))continue;let j=cs.indexOf(k);if(j<0)throw Error("child");cs.splice(j,1);if(i===x.length)abs=Array(q-x.length).fill(cs);else occ.push(cs)}
 if(x.length===r){let [v,m,w,t]=graph.map(BigInt),z=BigInt(q)-v,ns=[c2(v)-m,z*v,c2(z)];for(let j=0;j<=2;j++)if(ns[j])configs.push({k,cs:occ.concat(abs.slice(0,j)),mass:ns[j]*fac(r)})}
 else if(x.length===r-1){let [v,m,w,t]=graph.map(BigInt),t2=w-3n*t,t1=m*BigInt(q-2)-2n*t2-3n*t,t0=c3(BigInt(q))-t1-t2-t,ns=[t0,t1,t2,t];for(let j=0;j<=3;j++)if(ns[j])configs.push({k,cs:occ.concat(abs.slice(0,3-j)),mass:ns[j]*BigInt(r-1)*fac(r)/2n})}
 else configs.push({k,cs:occ.concat(abs),mass:count(q,x)*fac(r)/x.reduce((z,v)=>z*fac(v),1n)})
 }
 const den=BigInt(q)**BigInt(r)-BigInt(q);
 function score(rs){let lo=0n,hi=0n;for(let {k,cs,mass} of configs){let e=cs.map(c=>c.reduce((z,k)=>{if(!rs[k])throw Error("missing competitor "+k);return z+rs[k]},0n));if(e.some(x=>x<=0n))throw Error("rate");let [l,h]=integral(rs[k],e);lo+=mass*l;hi+=mass*h}return [lo,hi]}
 return {rates,score,den,configs:configs.length}
}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
let rows=[];
for(let [r,p,d,a,b,graph,previous] of [
[5,1,3,1,1,[6,3,0,0],"521215004737"],
[6,1,3,1,1,[8,4,0,0],"55721539633206722224531585862751603984084892643409"],
[7,1,3,5,4,[8,4,0,0],"58098846046801845411840441192714887359015524161471"],
[8,1,3,5,4,[10,5,0,0],"60629413797645577744398636217317377724773512905039"],
[9,1,3,5,4,[11,6,1,0],"628097078678"],
[10,1,3,5,4,[12,6,0,0],"64725566908993633288832047879246893471087711697638"],
[11,1,3,5,4,[13,78,858,286],"664364741653"]]){
 let extra=(r%2?[3,...Array((r-3)/2).fill(2)]:Array(r/2).fill(2)).join(",");
 let {rates,score,den,configs}=setup(r,p,d,a,b,extra,graph);let baseline=score(rates),baseFloor=baseline[0]*T/(S*den),baseCeil=(baseline[1]*T+S*den-1n)/(S*den);
 if(!String(baseFloor).startsWith(previous))throw Error("baseline "+r+" "+baseFloor);
 let rs=rates,best=baseline,steps=[],tested=0;
 for(let sweep=0;sweep<2;sweep++)for(let k of Object.keys(rs)){
  let start=rs,cur=best,choice=null;
  for(let [n,m] of [[1n,2n],[2n,1n],[2n,3n],[3n,2n]]){let trial=Object.fromEntries(Object.entries(start).map(([kk,v])=>[kk,v*(kk===k?n:m)]));let div=Object.values(trial).reduce(gcd);for(let kk in trial)trial[kk]/=div;let sc=score(trial);tested++;if(sc[0]>cur[1]){cur=sc;choice=trial}}
  if(choice){rs=choice;best=cur;steps.push(k)}
 }
 let lower=best[0]*T/(S*den),upper=(best[1]*T+S*den-1n)/(S*den);
 if(lower<=baseCeil)throw Error("no strict gain "+r);
 rows.push({r,q:r+2,graph,extra,configs,tested,accepted:steps.length,baseFloor:String(baseFloor),baseCeil:String(baseCeil),lower:String(lower),upper:String(upper),rates:Object.fromEntries(Object.entries(rs).map(([k,v])=>[k,String(v)]))})
}
return rows
}
console.log(JSON.stringify(replay(),null,2));
