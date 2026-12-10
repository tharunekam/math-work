const defs=[[5,20,[5],[2]],[11,10,[5],[3]],[31,30,[5],[4]],[71,70,[5,7],[1,1]],[911,70,[5,7],[1,2]],[141961,140,[5,7],[1,3]],[331,110,[5,11],[1,1]],[661,220,[5,11],[1,2]],[39161,110,[5,11],[1,3]],[474541,220,[5,11],[1,4]],[131,130,[5,13],[1,1]],[2081,130,[5,13],[1,2]]];
function primary(defs){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},lcm=(a,b)=>a/gcd(a,b)*b;
 const prime=p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return p>1};
 const inv=(a,m)=>{let [x,y]=[1n,0n],b=m;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inverse");return (x%m+m)%m};
 let period=12,M=2n,R=1n,rows=[];
 for(const [p,P,S,c] of defs){
  if(!prime(p))throw Error("prime");
  let vals=[],a=0,b=1;do{vals.push(a);[a,b]=[b,(a+b)%p];if(vals.length>P)throw Error("period")}while(a!==0||b!==1);
  if(vals.length!==P)throw Error("exact period");
  let Q=P/gcd(P,6),L=lcm(Q,12);period=lcm(period,L);
  if(Q/gcd(Q,12)!==S.reduce((a,b)=>a*b,1))throw Error("support");
  let cells=[];for(let u=1;u<L;u+=12)if(gcd(u,L)===1)cells.push(u);
  let hit=cells.filter(u=>S.every((v,i)=>u%v===c[i]));if(hit.length!==1)throw Error("tuple");
  let res=vals[6*hit[0]%P];if(!res||cells.filter(u=>vals[6*u%P]===res).join()!==hit.join())throw Error("fib hit");
  let bp=BigInt(p);R+=M*((((BigInt(res)-R)%bp+bp)%bp*inv(M%bp,bp))%bp);M*=bp;
  rows.push({p,P,S,c,res,cells:cells.length});
 }
 let total=0,avoid=0,exclusive=Array(rows.length).fill(0),hist={},witness=0;
 for(let u=1;u<period;u+=12)if(gcd(u,period)===1){
  total++;let hits=rows.map((r,i)=>r.S.every((v,j)=>u%v===r.c[j])?i:-1).filter(i=>i>=0);
  hist[hits.length]=(hist[hits.length]||0)+1;
  if(hits.length===0){avoid++;if(!witness)witness=u}if(hits.length===1)exclusive[hits[0]]++;
 }
 // Independent unit coordinates, scale probabilities exactly by 2880.
 let hubLoad=total-avoid,oldLoad=rows.reduce((s,r)=>s+total/r.S.reduce((a,p)=>a*(p-1),1),0);
 if(total!==2880||avoid!==180||oldLoad!==2928||hubLoad!==2700||exclusive.some(x=>!x))throw Error("counts");
 let leaves=[7,11,13].map(v=>({v,k:new Set(rows.filter(r=>r.S.includes(v)).map(r=>r.c[r.S.indexOf(v)])).size,s:v-1}));
 if(JSON.stringify(leaves)!==JSON.stringify([{v:7,k:3,s:6},{v:11,k:4,s:10},{v:13,k:2,s:12}]))throw Error("leaves");
 // (1/16)(1/2)(3/5)(5/6) = 1/64, strictly less than 1/16 actual.
 if(1*1*3*5*64!==16*2*5*6)throw Error("product");
 return {rows,period,M:String(M),R:String(R),total,avoid,witness,exclusive,hist,oldLoad:"61/60",groupedHub:"15/16",lambda:{5:"1/16",7:"1/2",11:"3/5",13:"5/6"},certifiedLower:"1/64",status:"PASS"};
}
function audit(defs,out){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 function fib(n,p){if(!n)return[0n,1n];let[a,b]=fib(n>>1,p),c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d]}
 let small=Array(691).fill(true);small[0]=small[1]=false;for(let p=2;p*p<small.length;p++)if(small[p])for(let k=p*p;k<small.length;k+=p)small[k]=false;
 let checks=0;for(const row of out.rows){let {p,P,S,c,res}=row;let bp=BigInt(p);if(Math.sqrt(p)>=small.length||small.some((x,d)=>x&&d*d<=p&&p%d===0))throw Error("prime");
 if(fib(P,bp).join()!=="0,1")throw Error("period");for(let d=1;d<P;d++)if(P%d===0&&fib(d,bp).join()==="0,1")throw Error("short period");
 if(BigInt(out.R)%bp!==BigInt(res)||!res)throw Error("CRT");}
 let total=0,avoid=0,hist={},exclusive=Array(defs.length).fill(0);
 for(let a=1;a<5;a++)for(let b=1;b<7;b++)for(let c=1;c<11;c++)for(let d=1;d<13;d++){
  let u=1;while(u%5!==a||u%7!==b||u%11!==c||u%13!==d)u+=12;if(u>=out.period)throw Error("CRT u");
  let hits=out.rows.map((r,i)=>{let h=fib(6*u,BigInt(r.p))[0]===BigInt(r.res);checks++;if(h!==r.S.every((v,j)=>u%v===r.c[j]))throw Error("predicate");return h?i:-1}).filter(i=>i>=0);
  total++;hist[hits.length]=(hist[hits.length]||0)+1;if(!hits.length)avoid++;if(hits.length===1)exclusive[hits[0]]++;
 }
 if(total!==out.total||avoid!==out.avoid||JSON.stringify(hist)!==JSON.stringify(out.hist)||exclusive.join()!==out.exclusive.join())throw Error("independent enumeration");
 // Exhaustive two-variable, two-atom-family nested-cell correlation regression.
 const cells=[15,3,12,1,2,4,8],atoms=[];for(const a of cells)for(const b of cells){let mask=0;for(let x=0;x<4;x++)for(let y=0;y<4;y++)if((a>>x&1)&&(b>>y&1))mask|=1<<(4*x+y);atoms.push({a,b,mask});}
 const families=[];for(let i=0;i<atoms.length;i++)for(let j=i;j<atoms.length;j++)families.push({i,j,mask:atoms[i].mask|atoms[j].mask});
 const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
 let tests=0,strict=0;const compatible=(a,b)=>(a.a&b.a)!==0&&(a.b&b.b)!==0;
 for(let i=0;i<families.length;i++)for(let j=i;j<families.length;j++){let f=families[i],g=families[j];if(![f.i,f.j].every(a=>[g.i,g.j].every(b=>compatible(atoms[a],atoms[b]))))continue;
  tests++;let x=16*pc(f.mask&g.mask),y=pc(f.mask)*pc(g.mask);if(x<y)throw Error("correlation");if(x>y)strict++;
 }
 if(!tests||!strict)throw Error("regression coverage");
 return {status:"PASS",checks,total,avoid,hist,exclusive,correlationFamilies:families.length,compatibleFamilyPairs:tests,strictPairs:strict};
}
const out=primary(defs);console.log(JSON.stringify({out,verification:audit(defs,out)},null,2));
