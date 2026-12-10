function primary(){
 const specs=[[5,20,"soft",[5],[1]],[11,10,"soft",[5],[1]],[31,30,"soft",[5],[1]],[61,60,"soft",[5],[2]],[13,28,"hard",[7],[1]],[71,70,"hard",[5,7],[1,6]],[89,44,"hard",[11],[1]],[331,110,"hard",[5,11],[1,10]],[79,78,"hard",[13],[1]],[131,130,"hard",[5,13],[1,12]],[919,102,"hard",[17],[1]],[1021,510,"hard",[5,17],[1,16]],[37,76,"hard",[19],[1]],[191,190,"hard",[5,19],[1,18]]];
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;}, lcm=(a,b)=>a/gcd(a,b)*b;
 const rows=[];
 for(let [p,P,group,support,chosen] of specs){
   for(let d=2;d*d<=p;d++)if(p%d===0)throw Error("not prime");
   let f=[],a=0,b=1;do{f.push(a);[a,b]=[b,(a+b)%p];if(f.length>P)throw Error("period too long");}while(a!==0||b!==1);if(f.length!==P)throw Error("period");
   let q=P/gcd(P,6),period=lcm(12,q),hits=new Map();let R;
   for(let u=1;u<period;u+=12){if(gcd(u,period)!==1)continue;let tuple=support.map(v=>u%v);let value=f[(6*u)%P];if(!hits.has(value))hits.set(value,[]);hits.get(value).push(tuple);if(tuple.join()===chosen.join())R=value;}
   if(!R||hits.get(R).length!==1||hits.get(R)[0].join()!==chosen.join())throw Error("not a single hit "+p);
   rows.push({p,P,q,group,support,chosen,R});
 }
 const leaves=[7,11,13,17,19],sizes=leaves.map(x=>x-1),prod=a=>a.reduce((x,y)=>x*y,1);
 const total=4*prod(sizes),hub1=prod(sizes.map(x=>x-2)),other=prod(sizes.map(x=>x-1)),avoid=hub1+3*other,success=3*other;
 const fr=(a,b)=>{let g=gcd(a,b);return [a/g,b/g]},mul=(x,y)=>fr(x[0]*y[0],x[1]*y[1]),add=(x,y)=>fr(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),lt=(x,y)=>x[0]*y[1]<y[0]*x[1],le=(x,y)=>!lt(y,x),fmt=x=>x.join("/");
 const conflict=(x,y)=>x.support.some((v,i)=>y.support.includes(v)&&x.chosen[i]!==y.chosen[y.support.indexOf(v)]);
 const hard=rows.filter(r=>r.group==="hard"),soft=rows.filter(r=>r.group==="soft"),x=r=>r.support.length===1?[1,3]:[1,8],oneMinus=t=>fr(t[1]-t[0],t[1]);
 let edges=[],bound=[1,1],hubLoad=[0,1];
 for(let r of hard){
   let nbr=hard.filter(s=>s!==r&&conflict(r,s));if(nbr.length!==1)throw Error("degree");
   for(let s of nbr)if(r.p<s.p)edges.push([r.p,s.p]);
   let pr=fr(1,prod(r.support.map(v=>v-1))),rhs=nbr.reduce((a,b)=>mul(a,oneMinus(x(b))),x(r));
   if(!le(pr,rhs))throw Error("LLL");
   bound=mul(bound,oneMinus(x(r)));if(r.support.includes(5))hubLoad=add(hubLoad,pr);
 }
 let intersections=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++){let a=[soft[i],soft[j],soft[k]],ok=!a.some(r=>a.some(s=>conflict(r,s)));if(ok){if(hard.some(r=>conflict(r,a[0])))throw Error("unexpected conflict");intersections.push(a.map(r=>r.p));}}
 if(intersections.length!==1)throw Error("triple");
 let R=1n,M=2n;for(let r of rows){let p=BigInt(r.p),j=0n;while((R+j*M)%p!==BigInt(r.R))j++;R+=j*M;M*=p;}
 let oldLower=fr(hubLoad[1],4*(hubLoad[1]-hubLoad[0]));if(!lt([1,4],oldLower))throw Error("strictness");
 return {rows,edges,M:String(M),R:String(R),total,avoid,success,hub1,other,avoid_lower:fmt(bound),success_lower:fmt(mul(bound,[3,4])),actual_conditional_triple:fmt(fr(hub1,avoid)),moment_upper:"1/4",prior_ungrouped_bound_lower:fmt(oldLower),hub_unconditional_load:fmt(hubLoad),intersections,status:"PASS"};
}
function cross(result){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 let leaves=[5,7,11,13,17,19],period=12*leaves.reduce((a,b)=>a*b,1);
 let max=Math.max(...result.rows.map(r=>r.p));let sieve=new Uint8Array(max+1).fill(1);sieve[0]=sieve[1]=0;for(let i=2;i*i<=max;i++)if(sieve[i])for(let j=i*i;j<=max;j+=i)sieve[j]=0;
 function F(n,p){if(n===0)return [0,1];let [a,b]=F(Math.floor(n/2),p),c=a*((2*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d];}
 let M=BigInt(result.M),R=BigInt(result.R),product=2n;
 let rows=result.rows.map(r=>{let {p,P}=r;if(!sieve[p]||F(P,p).join()!=="0,1")throw Error("prime or return");for(let j=1;j<P;j++)if(P%j===0&&F(j,p).join()==="0,1")throw Error("minimal period");if(R%BigInt(p)!==BigInt(r.R))throw Error("CRT");product*=BigInt(p);let table=Array.from({length:P},(_,u)=>F((6*u)%P,p)[0]===r.R);return {...r,table};});
 if(product!==M||R%2n!==1n||R>=M)throw Error("CRT product");
 let total=0,avoid=0,success=0,triples=0,counts=[0,0,0,0,0],marginal=Array(rows.length).fill(0);
 for(let u=1;u<period;u+=12){if(leaves.some(p=>u%p===0))continue;total++;let hard=false,soft=0;for(let i=0;i<rows.length;i++){let r=rows[i],hit=r.table[u%r.P];let predicted=r.support.every((v,j)=>u%v===r.chosen[j]);if(hit!==predicted)throw Error("tuple mismatch");if(hit){marginal[i]++;if(r.group==="hard")hard=true;else soft++;}}
 if(!hard){avoid++;counts[soft]++;if(soft<3)success++;if(soft===3)triples++;}}
 if(total!==result.total||avoid!==result.avoid||success!==result.success||triples!==result.hub1)throw Error("counts");
 // Exact mixed-precision abstract coupling regression on Z/4 x Z/9.
 const constraints=[[[0,2,0],[0,2,1],...Array.from({length:4},(_,i)=>[0,4,i])],Array.from({length:3},(_,i)=>[1,3,i]).concat(Array.from({length:9},(_,i)=>[1,9,i]))];
 let atoms=[...constraints[0].map(a=>[a]),...constraints[1].map(a=>[a]),...constraints[0].flatMap(a=>constraints[1].map(b=>[a,b]))];
 const pop=x=>{let n=0;while(x){n++;x&=x-1n;}return n;};const full=(1n<<36n)-1n;
 const masks=atoms.map(a=>{let m=0n;for(let x=0;x<4;x++)for(let y=0;y<9;y++)if(a.every(([v,q,r])=>[x,y][v]%q===r))m|=1n<<BigInt(9*x+y);return m;});
 let compatibleCases=0,inequalities=0;
 for(let i=0;i<atoms.length;i++){let a=masks[i],p=pop(a),compatible=[];for(let j=0;j<atoms.length;j++)if(i!==j&&(a&masks[j])!==0n)compatible.push(j);for(let j=0;j<compatible.length;j++)for(let k=j;k<compatible.length;k++){let b=masks[compatible[j]],c=masks[compatible[k]],z=full^(b|c),n=pop(z);compatibleCases++;if(n){inequalities++;if(36*pop(a&z)>p*n)throw Error("coupling regression");}}}
 return {status:"PASS",total,avoid,success,triples,counts,marginal,mixed_precision_atoms:atoms.length,compatible_pair_cases:compatibleCases,nonempty_avoidance_inequalities:inequalities};
}
const p=primary();console.log(JSON.stringify({primary:p,cross:cross(p)},null,2));
