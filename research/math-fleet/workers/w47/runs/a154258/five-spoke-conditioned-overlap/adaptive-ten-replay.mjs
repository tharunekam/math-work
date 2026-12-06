const raw={"2":"2,3,1,3,3,4,2,5,4,6,3,7,4,7,3,5,4,7,4,8,4,10,6,12,8,12,4,8,5,10,6,11,7,14,8,15,6,12,8,15,10,19,10,20,8,17,11,21,12,22,13,25,14,27,18,35","3":"15,29,20,38,23,43,27,52,34,66,37,70,24,46,27,51,32,63,41,79,44,84,35,68,43,83,54,104,58,111,48,93,60,116,65,124,73,141,79,151,99,190,39,76,44,85,53,102,68,129,72,138,58,111,71,135,90,170,95,182,79,151,100,190,106,203,120,231,129,247,163,312,69,133,84,161,106,203,113,217,94,180,119,228,127,243,144,276,154,295,194,372,124,238,156,300,167,320,190,364,203,389,256,492,213,409,227,436,287,550,348,667","4":"228,437,256,490,310,594,391,749,418,801,337,646,409,784,516,989,551,1057,458,878,578,1107,617,1184,701,1344,749,1436,945,1812,402,770,487,935,615,1179,657,1260,546,1048,689,1321,736,1411,836,1602,893,1712,1127,2161,720,1382,909,1743,972,1863,1102,2115,1179,2260,1486,2852,1235,2370,1320,2532,1665,3196,2020,3878,658,1262,798,1531,1007,1931,1076,2064,894,1715,1128,2164,1205,2312,1369,2626,1462,2806,1845,3541,1180,2264,1488,2856,1591,3052,1806,3466,1930,3704,2434,4675,2023,3883,2162,4150,2727,5236,3308,6354,1407,2700,1774,3406,1897,3640,2153,4133,2301,4417,2902,5574,2411,4630,2577,4949,3251,6244,3944,7577,3182,6112,3401,6533,4291,8242,5205,10001,5830,11203","5":"12903,15537,19367,20653,17298,21619,23036,25968,27691,34596,22569,28155,30039,33882,36109,45182,37774,40290,50328,60740,26662,33323,35500,40122,42815,53449,44774,47679,59715,71810,58463,62313,77893,93824,104687,42814,53443,57017,64405,68624,86000,71793,76590,95793,115641,93814,100028,125284,151010,168679,111255,118735,148425,178978,199711,261272"};
function replay(raw){
 const V=[7,11,13,17,19,23,29,31], B=[[2,0],[4,0],[0,2],[2,2],[4,2]];
 const subsets=(m,k)=>{let a=[];for(let s=m;s;s=(s-1)&m)if(pc(s)===k)a.push(s);return a};
 const pc=x=>{let n=0n;for(let y=BigInt(x);y;y&=y-1n)n++;return Number(n)};
 const masksOf=k=>Array.from({length:256},(_,i)=>i).filter(i=>pc(i)===k).sort((a,b)=>{let aa=V.filter((_,i)=>a>>i&1),bb=V.filter((_,i)=>b>>i&1);for(let i=0;i<k;i++)if(aa[i]!==bb[i])return aa[i]-bb[i];return 0});
 const R={};for(let k=2;k<=5;k++){let t=raw[k].split(",").map(BigInt),m=masksOf(k);if(t.length!==m.length*(k===5?1:2))throw Error("rank length");m.forEach((s,i)=>R[s]=k===5?t[i]:t[2*i]+t[2*i+1]);}
 const refinements=[[13,19,23,262],[13,19,29,331],[13,23,29,402],[19,23,29,595],[13,19,31,353],[13,23,31,429],[19,23,31,633],[13,29,31,540],[19,29,31,800],[23,29,31,970]];
 for(let [a,b,c,n] of refinements){let m=[a,b,c].reduce((x,q)=>x|1<<V.indexOf(q),0);if(R[m]<BigInt(n))throw Error("not refinement");R[m]=BigInt(n)}
 const check=(v,msg)=>{if(!v)throw Error(msg)};
 const factors=n=>{let out=[];for(let d=2n;d*d<=n;d+=(d===2n?1n:2n)){if(n%d===0n){out.push(d);while(n%d===0n)n/=d}}if(n>1n)out.push(n);return out};
 const luc=q=>{let a=2n,b=1n;for(let i=0;i<q;i++)[a,b]=[b,a+b];return a};
 let data={},histChecks=0;
 for(const q of V){let l=luc(q),pp=[...new Set([...factors(l),...factors(l*l+3n)].filter(p=>p!==2n))];data[q]=pp.map(p=>{
 let a=0n,b=1n,f=[];for(let i=0;i<=6*q+5;i++){f.push(a);[a,b]=[b,(a+b)%p]}
 let period=0;for(let i=1;i<=6*q;i++)if(f[i]===0n&&f[i+1]===1n){period=i;break}
 check(period===2*q||period===6*q,"singleton exact period");
 return B.map(([s,t])=>{let m=new Map(),count=new Map();for(let i=0;i<q;i++)for(let j=0;j<q;j++){let r=(f[s+6*i]+f[t+6*j]**2n)%p; m.set(r,(m.get(r)||0n)|(1n<<BigInt(j)));count.set(r,(count.get(r)||0)+1);histChecks++}
 return {p,m,H:Math.max(...count.values())}})
 });for(let i=0;i<5;i++){let H=data[q].reduce((a,v)=>a+v[i].H,0);check(q-Math.floor(H/q)>=(q===7?6:q===13?12:q===23?22:q===29?28:q),"alphabet");}}
 let searches=[];
 function blocked(q,bb){let groups=data[q].map(arr=>{let rr=new Set(bb.flatMap(i=>[...arr[i].m.keys()]));let z=[...new Set([...rr].map(r=>bb.reduce((u,i,j)=>u|((arr[i].m.get(r)||0n)<<BigInt(q*j)),0n)))];z.sort((a,b)=>pc(b)-pc(a));return z.filter((x,i)=>!z.slice(0,i).some(y=>(x&y)===x));});
 groups.sort((a,b)=>Math.max(...b.map(pc))-Math.max(...a.map(pc)));let nodes=0,memo=new Map();
 function rec(i,m){nodes++;if(!m)return true;if(i===groups.length)return false;let key=i+":"+m;if(memo.has(key))return memo.get(key);let upper=groups.slice(i).reduce((a,g)=>a+Math.max(...g.map(x=>pc(x&m))),0);if(upper<pc(m))return false;let nxt=[...new Set(groups[i].map(x=>m&~x))].sort((a,b)=>pc(a)-pc(b));let ok=nxt.some(x=>rec(i+1,x));memo.set(key,ok);return ok}
 let ans=rec(0,(1n<<BigInt(q*bb.length))-1n);searches.push({q,bb,nodes,blocked:ans});return ans;}
 for(const q of [7,29])for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){if(q===29&&((i<3)!==(j<3)))continue;check(!blocked(q,[i,j]),"simultaneous block "+q);}
 check(!blocked(13,[0,1]),"13 double block");for(const i of [2,3,4])check(!blocked(13,[i]),"13 full");
 for(const i of [0,2,3,4])check(!blocked(23,[i]),"23 full");
 function num(U,A,k){let prod=m=>V.reduce((a,_,i)=>m>>i&1?a*BigInt(A[i]):a,1n), pairs=subsets(U,2),z=prod(U);for(let e of pairs)z-=R[e]*prod(U^e);for(let i=0;i<pairs.length;i++)for(let j=i+1;j<pairs.length;j++){let e=pairs[i],f=pairs[j];if(!(e&f))z+=R[e]*R[f]*prod(U^e^f)}
 let costs=[];for(let j=3;j<=5;j++)for(let e of subsets(U,j)){let c=U^e;costs.push(R[e]*(prod(c)-(pc(c)===2?R[c]:0n)))}costs.sort((a,b)=>a>b?-1:a<b?1:0);return z-costs.slice(0,k).reduce((a,b)=>a+b,0n)}
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a, fmt=([a,b])=>`${a/gcd(a,b)}/${b/gcd(a,b)}`, lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
 const result={histChecks,searches,parities:[]};
 for(const odd of [false,true]){let n=odd?2:3,all=[];for(let x=-1;x<n;x++)for(let y=-1;y<(odd?0:2);y++)for(let z=-1;z<n;z++){let AA=[];for(let b=0;b<n;b++){let A=V.slice();if(x===b)A[0]--;if(y===b)A[2]--;if(z===b)A[6]--;if(!odd&&b===1)A[5]--;let den=A.reduce((a,v)=>a*BigInt(v),1n);for(let k=0;k<5;k++)for(let u of masksOf(k))check(num(u,A,16)>0n,"small restriction");AA.push({A,den})}all.push({x,y,z,AA});}
 let rows=[];for(let U of masksOf(5)){let worst=null,lim=null;for(let {x,y,z,AA} of all){let best=null;for(let {A,den} of AA){let value=[num(U,A,10)*num(255^U,A,16),den];if(!best||lt(best,value))best=value}if(!worst||lt(best,worst)){worst=best;lim=[x,y,z]}}check(worst[0]>0n,"ten-support failure");rows.push({U:V.filter((_,i)=>U>>i&1),minimum:fmt(worst),lim,n:worst[0].toString(),d:worst[1].toString()})}
 let min=rows.reduce((a,b)=>lt([BigInt(b.n),BigInt(b.d)],[BigInt(a.n),BigInt(a.d)])?b:a);result.parities.push({odd,allocations:all.length,minimum:min,rows});}
 return result;
}
console.log(JSON.stringify(replay(raw),null,2));
