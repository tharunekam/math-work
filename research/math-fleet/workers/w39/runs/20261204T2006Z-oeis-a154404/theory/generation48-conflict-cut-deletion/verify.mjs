const specs=[[3,8,"core",[],[]],[5,20,"soft",[5],[1]],[11,10,"soft",[5],[1]],[31,30,"soft",[5],[1]],[61,60,"soft",[5],[2]],[13,28,"hard",[7],[1]],[29,14,"hard",[7],[2]],[211,42,"hard",[7],[3]],[421,84,"hard",[7],[4]],[71,70,"hard",[5,7],[1,6]],[89,44,"hard",[11],[1]],[199,22,"hard",[11],[2]],[19801,132,"hard",[11],[3]],[9901,66,"hard",[11],[4]],[331,110,"hard",[5,11],[1,10]],[79,78,"hard",[13],[1]],[233,52,"hard",[13],[2]],[521,26,"hard",[13],[3]],[859,78,"hard",[13],[4]],[135721,156,"hard",[13],[5]],[131,130,"hard",[5,13],[1,12]],[919,102,"hard",[17],[1]],[1597,68,"hard",[17],[2]],[3469,102,"hard",[17],[3]],[3571,34,"hard",[17],[4]],[6376021,204,"hard",[17],[5]],[1021,510,"hard",[5,17],[1,16]],[37,76,"hard",[19],[1]],[113,76,"hard",[19],[2]],[229,114,"hard",[19],[3]],[797,228,"hard",[19],[4]],[9349,38,"hard",[19],[5]],[54833,228,"hard",[19],[6]],[95419,114,"hard",[19],[7]],[191,190,"hard",[5,19],[1,18]]];
function verify(specs){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;},lcm=(a,b)=>a/gcd(a,b)*b,prod=a=>a.reduce((x,y)=>x*y,1);
 const frac=(a,b)=>{let g=gcd(a,b);return [a/g,b/g]},add=(a,b)=>frac(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],fmt=a=>a.join("/");
 const rows=specs.map(([p,P,group,support,chosen])=>{for(let d=2;d*d<=p;d++)if(p%d===0)throw Error("prime");let f=[],a=0,b=1;do{f.push(a);[a,b]=[b,(a+b)%p];if(f.length>P)throw Error("period");}while(a||b!==1);if(f.length!==P)throw Error("period");let Q=P/gcd(P,6),period=lcm(12,Q),hit=[],R;for(let u=1;u<period;u+=12)if(gcd(u,period)===1){let tuple=support.map(v=>u%v),val=f[6*u%P];hit.push([tuple,val]);if(tuple.join()===chosen.join())R=val;}if(!R||hit.filter(a=>a[1]===R).length!==1)throw Error("hit");return {p,P,Q,group,support,chosen,R};});
 let leaves=[7,11,13,17,19],sizes=leaves.map(x=>x-1),hard=rows.filter(r=>r.group==="hard"),soft=rows.filter(r=>r.group==="soft"),hs=leaves.map(v=>hard.filter(r=>r.support.length===1&&r.support[0]===v).length);
 if(hs.join()!=="4,4,5,5,7"||rows[0].R!==2)throw Error("inventory");
 let hub=[0,1],cut=[0,1],lambda=[1,2],budgets={5:"1/2"};
 for(let i=0;i<leaves.length;i++){let s=sizes[i],h=hs[i];let ell=leaves[i],L=frac(s-h-1,s);budgets[ell]=fmt(L);hub=add(hub,frac(1,4*(s-h-1)));cut=add(cut,frac(1,4*(s-h)-1));lambda=mul(lambda,L);}
 if(!lt(hub,[1,2])||!lt([1,4],cut)||!lt([27,256],[1,6]))throw Error("bounds");
 let maxHub=frac(cut[1]-cut[0],cut[1]),old=frac(3*maxHub[1],4*maxHub[0]);if(!lt([1,1],old))throw Error("old moment");
 let pairs=[];for(let i=0;i<soft.length;i++)for(let j=i+1;j<soft.length;j++)if(soft[i].chosen[0]===soft[j].chosen[0]){if(hard.some(r=>r.support.includes(5)&&r.chosen[r.support.indexOf(5)]!==soft[i].chosen[0]))throw Error("conflict");pairs.push([soft[i].p,soft[j].p]);}if(pairs.length!==3)throw Error("pairs");
 let total=4*prod(sizes),hub1=prod(sizes.map((s,i)=>s-hs[i]-1)),other=prod(sizes.map((s,i)=>s-hs[i])),avoid=hub1+3*other,success=3*other;
 let R=1n,M=2n,mod=(x,p)=>(x%p+p)%p;
 function inv(a,p){let t=0n,b=1n,r=p,s=mod(a,p);while(s){let q=r/s;[r,s]=[s,r-q*s];[t,b]=[b,t-q*b];}if(r!==1n)throw Error("inverse");return mod(t,p);}
 for(let r of rows){let p=BigInt(r.p);R+=mod((BigInt(r.R)-R)*inv(M,p),p)*M;M*=p;}
 return {status:"PASS",rows,budgets,hubCost:fmt(hub),lambdaProduct:fmt(lambda),universalHubCost:fmt(cut),maxHub:fmt(maxHub),priorUnweightedPairSumLower:fmt(old),compatiblePairs:pairs,coreHits:1,newPairSumUpper:"3/4",successLower:fmt(mul(lambda,[1,4])),actualPairSum:fmt(frac(3*hub1,avoid)),total,hub1,other,avoid,success,R:String(R),M:String(M)};
}
function audit(a){
 let leaves=[5,7,11,13,17,19],period=12*leaves.reduce((a,b)=>a*b,1),max=Math.max(...a.rows.map(r=>r.p)),sieve=new Uint8Array(max+1).fill(1);sieve[0]=sieve[1]=0;for(let i=2;i*i<=max;i++)if(sieve[i])for(let j=i*i;j<=max;j+=i)sieve[j]=0;
 function F(n,p){if(!n)return[0,1];let[x,y]=F(Math.floor(n/2),p),c=x*((2*y-x+p)%p)%p,d=(x*x+y*y)%p;return n%2?[d,(c+d)%p]:[c,d];}
 let R=BigInt(a.R),M=BigInt(a.M),product=2n,rows=a.rows.map(r=>{let{p,P}=r;if(!sieve[p]||F(P,p).join()!=="0,1"||R%BigInt(p)!==BigInt(r.R))throw Error("prime/return/CRT");for(let j=1;j<P;j++)if(P%j===0&&F(j,p).join()==="0,1")throw Error("minimal period");product*=BigInt(p);return {...r,table:Array.from({length:P},(_,u)=>F(6*u%P,p)[0]===r.R)};});if(product!==M||R%2n!==1n||R>=M)throw Error("CRT product");
 let total=0,avoid=0,success=0,pairs=0,counts=[0,0,0,0,0],marginal=Array(rows.length).fill(0);
 for(let u=1;u<period;u+=12){if(leaves.some(p=>u%p===0))continue;total++;let hard=false,soft=0,core=0;for(let i=0;i<rows.length;i++){let r=rows[i],hit=r.table[u%r.P];if(hit!==r.support.every((v,j)=>u%v===r.chosen[j]))throw Error("tuple mismatch");if(hit){marginal[i]++;if(r.group==="hard")hard=true;else if(r.group==="soft")soft++;else core++;}}if(core!==1)throw Error("core");if(!hard){avoid++;counts[soft]++;if(soft+core<=2)success++;pairs+=soft*(soft-1)/2;}}
 if(total!==a.total||avoid!==a.avoid||success!==a.success||pairs!==3*a.hub1)throw Error("counts");
 let z=0,bz=0;for(let x=0;x<2;x++)for(let y=0;y<4;y++)if(!(x===1&&y===0)){z++;if(x===0)bz++;}if(z!==7||bz!==4||3*bz>2*z)throw Error("abstract cut");
 return {status:"PASS",total,avoid,success,pairs,counts,marginal,abstract:{total:8,avoid:z,externalAndAvoid:bz}};
}
const p=verify(specs);console.log(JSON.stringify({primary:p,audit:audit(p)},null,2));
