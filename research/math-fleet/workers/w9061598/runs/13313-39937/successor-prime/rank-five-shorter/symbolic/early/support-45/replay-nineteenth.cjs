"use strict";
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const dir=__dirname,root=path.resolve(dir,'../../../..'),read=q=>JSON.parse(fs.readFileSync(path.join(dir,q),'utf8'));
const plan=read('early-conditional.json'),old=read('../../profiles.json'),next=read('next-19.json');
const model=require(path.join(root,'wide-fixed-rank-tail.cjs')).makeWideTail({rank:5,minRRoot:2**56});
const C=22169901989008385n,full=12734989917602n,calc=[];
const powers=[2n**3328n,13313n**64n,39937n**64n,1238926361552897n**8n,93461639715357977769163558199606896584051237541638188580280321n**2n,C*C];
let inside=0,total=0;
for(const v of old)for(const f of v.forms)for(const [low,high] of f.ranges){
 total++;if(BigInt(high)<=full){inside++;continue;}
 assert.equal(v.names.length,17);
 let a=4194304n,b=4196191n,A=a,B=b;
 for(const x of powers){A*=x+1n;B*=x;}
 for(const t of v.names){const x=BigInt(t);A*=x+1n;B*=x;a*=x+1n;b*=x;}
 const D=B-A,M=1n<<73n,j=BigInt(f.j),q0=13313n*j-1n,w=39936n*j;
 const raw=a/(b-a)+1n;let lo=(raw-q0+w-1n)/w;if(lo<full+1n)lo=full+1n;
 const cut=M*A/(M*D-14n*B),crit=(cut-q0)/w,hi=BigInt(high),bad=crit<hi?crit:hi,start=bad>=lo?bad+1n:lo,q=q0+w*start;
 assert(start<=hi&&((D*q-A)*M>14n*B*q));
 calc.push({origin:v.origin,suffix:v.suffix,names:v.names,j:f.j,firstOriginK:low,lastOriginK:high,firstOutsideK:String(lo),pole:bad>=lo?[String(lo),String(bad),String(bad-lo+1n)]:[],firstK:String(start),nextCut:String(14n*B*q/(D*q-A)+1n),bitCut:73});
}
assert.equal(total,1010);assert.equal(inside,1002);assert.deepEqual(calc,plan.rows);
function enumerateNineteenth(names, form, model) {
  const marks = [13313n, 39937n, 1238926361552897n,
    93461639715357977769163558199606896584051237541638188580280321n];
  const powers = [2n**3328n, marks[0]**64n, marks[1]**64n,
    marks[2]**8n, marks[3]**2n, 22169901989008385n**2n];
  const prefix=names.map(BigInt),j=BigInt(form.j),R=13313n,W=39936n;
  const r=k=>R+W*k, q=k=>j*r(k)-1n;
  let a=4194304n,b=4196191n,tips=[31n,223n,607n];
  for(const v of prefix){a*=v+1n;b*=v;tips=tips.filter(p=>(v+1n)%p!==0n);tips.push(v);}
  let A=a,B=b;for(const x of powers){A*=x+1n;B*=x;}
  const M=2n**73n;
  const near=M*A/((B-A)*M-14n*B),raw=a/(b-a);
  const floor=near>raw?near:raw,affine0=q(0n),stride=j*W;
  let lo=BigInt(form.firstK),hi=BigInt(form.lastK);
  if(floor>=affine0){const lower=(floor-affine0)/stride+1n;if(lower>lo)lo=lower;}
  const terms=[];
  if(lo>hi)return {first:String(lo),last:String(hi),maxNext:"0",terms};
  const firstQ=q(lo),D=(B-A)*firstQ-A,upper=14n*B*firstQ/D;
  if(D<=0n||upper>=M||upper>=r(lo)**2n-1n)throw Error("failed source bound");
  if(upper<=firstQ)return {first:String(lo),last:String(hi),maxNext:String(upper),terms};
  const used=tips.filter(x=>j%x===0n),free=tips.filter(x=>j%x!==0n);
  const firstGt=value=>value<affine0?0n:(value-affine0)/stride+1n;
  const lastLe=value=>value<affine0?-1n:(value-affine0)/stride;
  for(const Q of model.candidates(prefix,firstQ+1n,upper)){
    if(used.some(p=>(Q+1n)%p===0n))continue;
    const coeff=b*Q-a*(Q+1n);if(coeff<=0n)continue;
    let l=firstGt(a*(Q+1n)/coeff),h=lastLe(Q-1n);
    const scale=(B-A)*Q-14n*B;
    if(scale>0n){const edge=lastLe(A*Q/scale);if(edge<h)h=edge;}
    if(l<lo)l=lo;if(h>hi)h=hi;if(l>h)continue;
    if(a*(q(l)+1n)*(Q+1n)>=b*q(l)*Q||((B-A)*q(h)-A)*Q>14n*B*q(h)||q(h)>=Q)throw Error("named endpoints");
    terms.push(["named",String(Q),String(l),String(h)]);
  }
  const max=upper/r(lo)+2n,odds=[1n];
  for(const p of marks){const previous=odds.slice();for(const d of previous)for(let v=d*p;v<=max;v*=p)odds.push(v);}
  for(const p of free){const previous=odds.slice();for(const v of previous)if(v*p<=max)odds.push(v*p);}
  const multipliers=new Set();
  for(const v of odds)for(let m=2n*v;m<=max;m*=2n)multipliers.add(m);
  const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x;};
  function variable(kind,m,A0,B0){
    if(gcd(A0,B0)!==1n)return;
    const Q=k=>A0+B0*k;
    const nonabundant=k=>a*(q(k)+1n)*(Q(k)+1n)<b*q(k)*Q(k);
    const small=k=>((B-A)*q(k)-A)*Q(k)<=14n*B*q(k);
    if(!nonabundant(hi)||!small(lo))return;
    let left=lo,right=hi;
    while(left<right){const mid=(left+right)/2n;if(nonabundant(mid))right=mid;else left=mid+1n;}
    const l=left;left=lo;right=hi;
    while(left<right){const mid=(left+right+1n)/2n;if(small(mid))left=mid;else right=mid-1n;}
    const h=left;if(l>h)return;
    if(!nonabundant(l)||!small(h)||Q(l)<=q(l)||Q(h)<=q(h))throw Error("variable endpoints");
    terms.push([kind,String(m),String(l),String(h)]);
  }
  for(const m of [...multipliers].sort((x,y)=>x<y?-1:x>y?1:0)){
    if(m>j&&m%3n===1n&&m*r(lo)-1n<=upper)variable("sibling",m,m*R-1n,m*W);
    if(m%3n===2n&&m*firstQ-1n<=upper)variable("descendant",m,m*(j*R-1n)-1n,m*j*W);
  }
  return {first:String(lo),last:String(hi),maxNext:String(upper),terms};
}

const outputs=calc.map((r,i)=>({i,...enumerateNineteenth(r.names,{j:r.j,firstK:r.firstK,lastK:r.lastOriginK},model)}));
assert.deepEqual(outputs,next);console.log(total,inside,calc.length,outputs.map(z=>z.terms.length));
