"use strict";

class Rational {
  constructor(a,b=1n) {
    a=BigInt(a);b=BigInt(b);
    if(!b)throw Error("Zero denominator");
    if(b<0n){a=-a;b=-b}
    let x=a<0n?-a:a,y=b;
    while(y){const r=x%y;x=y;y=r}
    this.n=a/x;this.d=b/x;
  }
  plus(q){return new Rational(this.n*q.d+q.n*this.d,this.d*q.d)}
  minus(q){return new Rational(this.n*q.d-q.n*this.d,this.d*q.d)}
  times(q){return new Rational(this.n*q.n,this.d*q.d)}
  over(q){return new Rational(this.n*q.d,this.d*q.n)}
  compare(q){const v=this.n*q.d-q.n*this.d;return v<0n?-1:v>0n?1:0}
  toJSON(){return [String(this.n),String(this.d)]}
}

function optimize(st, groups, H) {
  const n=st.X.length, m=groups.length, Q=(a,b)=>new Rational(a,b);
  const floor=Q(2,H-1), one=Q(1), zero=Q(0);
  const matrix=st.X.map((_,i)=>[
    ...groups.map(x=>(x.mask&(1<<i))?one:zero),
    ...st.X.map((_,k)=>k===i?one:zero),
    one
  ]);
  const basis=st.X.map((_,i)=>m+i);
  const reduced=groups.map(g=>Q(2,g.q-1).minus(floor.times(Q(g.U.length)))).concat(st.X.map(()=>zero));
  let value=zero;
  for(let iteration=0;;iteration++){
    if(iteration>1024)throw Error("Simplex did not stop");
    const col=reduced.findIndex(r=>r.n>0n);
    if(col<0)break;
    let row=-1,limit=null;
    for(let i=0;i<n;i++)if(matrix[i][col].n>0n){
      const ratio=matrix[i].at(-1).over(matrix[i][col]);
      if(row<0||ratio.compare(limit)<0||(ratio.compare(limit)===0&&basis[i]<basis[row])){row=i;limit=ratio}
    }
    if(row<0)throw Error("Unbounded resource allocation");
    const pivot=matrix[row][col];
    matrix[row]=matrix[row].map(a=>a.over(pivot));
    for(let i=0;i<n;i++)if(i!==row){
      const mult=matrix[i][col];
      if(mult.n)matrix[i]=matrix[i].map((a,k)=>a.minus(mult.times(matrix[row][k])));
    }
    const gain=reduced[col];
    value=value.plus(gain.times(matrix[row].at(-1)));
    for(let k=0;k<reduced.length;k++)reduced[k]=reduced[k].minus(gain.times(matrix[row][k]));
    basis[row]=col;
  }
  const prices=st.X.map((_,i)=>floor.minus(reduced[m+i]));
  const shares=groups.map(()=>zero);
  for(let i=0;i<n;i++)if(basis[i]<m)shares[basis[i]]=matrix[i].at(-1);
  const total=prices.reduce((a,b)=>a.plus(b),zero);
  if(total.compare(value.plus(floor.times(Q(n))))!==0)throw Error("Primal and dual did not meet");
  for(let i=0;i<n;i++){
    const sum=groups.reduce((s,g,j)=>(g.mask&(1<<i))?s.plus(shares[j]):s,zero);
    if(sum.compare(one)>0||prices[i].compare(floor)<0)throw Error("Infeasible resource price");
  }
  for(let j=0;j<m;j++){
    const g=groups[j];
    const paid=prices.reduce((s,price,i)=>(g.mask&(1<<i))?s.plus(price):s,zero);
    if(paid.compare(Q(2,g.q-1))<0||shares[j].n<0n)throw Error("Infeasible prime price");
  }
  const twoK=6n*st.X.reduce((s,f)=>s*BigInt(f),1n);
  const budget=one.minus(Q(st.D,twoK)).minus(Q(1,2097153)).minus(Q(8,3*(8192-2))).minus(Q(1,1n<<100n));
  return {H,floor,total,slack:budget.minus(total),prices,
    positiveShares:groups.map((g,j)=>({...g,share:shares[j]})).filter(x=>x.share.n>0n)};
}

function findLeast(st,groups,high){
  let lo=2,hi=high;
  if(optimize(st,groups,hi).slack.n<=0n)throw Error("Missing upper bound");
  while(lo<hi){
    const m=Math.floor((lo+hi)/2);
    if(optimize(st,groups,m).slack.n>0n)hi=m;else lo=m+1;
  }
  const below=optimize(st,groups,lo-1),at=optimize(st,groups,lo);
  if(below.slack.n>0n||at.slack.n<=0n)throw Error("Wrong least horizon");
  return {least:lo,below,at};
}
function checkedPrime(n){
  if(n<2||!Number.isSafeInteger(n))return false;
  for(let d=2;d*d<=n;d++)if(n%d===0)return false;
  return true;
}

function priceGroups(st,z,horizon){
  const groups=[];
  for(let mask=1;mask<2**st.X.length;mask++){
    const U=st.X.filter((_,i)=>mask&(1<<i));
    let prod=U.reduce((a,v)=>a*BigInt(v),1n),k=0;
    while(2n*prod<=BigInt(horizon)+1n){
      prod*=2n;k++;
      const q=Number(prod-1n);
      if(q>=z&&checkedPrime(q)){groups.push({mask,U,k,q});break}
    }
  }
  return groups.sort((a,b)=>a.q-b.q);
}

function witnessAt(input,fit,check){
  const {st,row}=input;
  const H=fit.least,z=row.z;
  const Q=(a,b)=>new Rational(a,b);
  if(H<2||z<st.b+1||H>2097152||6*z-1>2097153)throw Error("Invalid special or floor regime");
  if(2**13-1<z||!checkedPrime(8191))throw Error("Invalid exponent obstruction");
  if(Array.from({length:13},(_,k)=>2**k-1).some(q=>q>=z&&checkedPrime(q)&&![23,137,547].includes(q)))
    throw Error("A smaller Mersenne prime blocks e=13");
  const charges=fit.at.prices;
  // Reducing a/b gives a/gcd(a,b) in the numerator.
  const scale=charges.map(x=>x.d).concat(fit.at.floor.d).reduce((a,b)=>new Rational(a,b).n*b,1n);
  const units=x=>String((scale/x.d)*x.n);
  const w={z,H,e:13,scale:String(scale),rate:units(fit.at.floor),costs:charges.map(units),children:row.children};
  if(!check(st,w))throw Error("W114's original complete row verifier rejected the exact optimum");
  const below=fit.below,occupied=new Map();
  let dual=Q(0);
  for(const g of below.positiveShares){
    if(g.share.compare(Q(1))!==0||!checkedPrime(g.q))throw Error("Expected a disjoint prime lower certificate");
    const value=2n**BigInt(g.k)*g.U.reduce((a,b)=>a*BigInt(b),1n)-1n;
    if(value!==BigInt(g.q)||g.q<z)throw Error("Invalid charged prime expression");
    for(const f of g.U){
      if(!st.X.includes(f)||occupied.has(f))throw Error("Overlapping lower certificate");
      occupied.set(f,g.q);
    }
    dual=dual.plus(Q(2,g.q-1));
  }
  dual=dual.plus(Q(st.X.length-occupied.size).times(below.floor));
  if(dual.compare(below.total)!==0||below.slack.n>=0n||fit.at.slack.n<=0n)
    throw Error("The strict budget boundary did not change sign");
  return {witness:w,disjoint_lower:below.positiveShares.map(x=>({prime:x.q,k:x.k,U:x.U})),unpaid_factors:st.X.filter(x=>!occupied.has(x))};
}
function run(numerical){
  const fs=require("node:fs"),path=require("node:path"),hash=require("node:crypto");
  function pinned(name,blob){
    const bytes=fs.readFileSync(path.join(numerical,name));
    if(hash.createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex")!==blob)
      throw Error("Changed W114 original "+name);
    return bytes.toString("utf8");
  }
  pinned("47-degree-replay.cjs","901a5273ac2c776c8e0540cbc5f5921e53c18df6");
  pinned("high_horizon.cjs","3c539a1ed30c7160924bae83f4bbadab5a916f3f");
  pinned("high47.cjs","05a92e9e9707276fca3c6b7c52c29e6a97b84537");
  const {DegreeReader}=require(path.join(numerical,"47-degree-replay.cjs"));
  const {check}=require(path.join(numerical,"high47.cjs"));
  const meta=JSON.parse(pinned("47-degree-v2-cursors.json","69d229c8f7c0189e87e45cc70ee1249000dfc985"));
  const reader=new DegreeReader(pinned("47-degree-v2.lean","55cc2f51e4ea2e0e7de456c96ecf1d8aac56a8b6"),meta);
  const starts={191:meta.cut_start_end[474][1],257:meta.cut_start_end[475][1],
               281:meta.cut_start_end[475][2],383:meta.cut_start_end[476][1]};
  const roots=require("../registered-four-children.json"), output=[];
  for(const entry of roots){
    const p=entry.root.b,st={level:41,b:p,c:0,D:String(1n<<BigInt(entry.root.exponent)),X:entry.root.X};
    const cursor=starts[p];
    [reader.bit,reader.byte,reader.index,reader.next]=cursor;
    const row=reader.step(st,null);
    if(!check(st,row))throw Error("Invalid original root "+p);
    const groups=priceGroups(st,row.z,row.H),fit=findLeast(st,groups,row.H);
    output.push({st,original_cursor:cursor,original_row:row,groups,least_horizon:fit.least,below:fit.below,
      attained:fit.at,...witnessAt({st,row},fit,check)});
  }
  return output;
}
if(require.main===module){
  if(!process.argv[2])throw Error("Pass the original W114 numerical directory at 65636a5254d440b7e5af90fe02a3531c0cb5b653");
  process.stdout.write(JSON.stringify(run(require("node:path").resolve(process.argv[2])),null,2)+"\n");
}
module.exports={Rational,optimize,findLeast,priceGroups,witnessAt,run};
