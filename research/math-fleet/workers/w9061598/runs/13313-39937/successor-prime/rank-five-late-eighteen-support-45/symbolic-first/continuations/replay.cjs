"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");const dir=__dirname,root=path.resolve(dir,"../../..");
const {result,inputs}=require("../../finite-replay.cjs");const forms=result.flatMap(z=>(z.forms||[]).map(f=>({parent:z.index,...f})));assert.equal(forms.length,3999);
let core=fs.readFileSync(path.join(root,"wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0].replace("const rFloor=1n<<48n","const rFloor=1n<<52n");assert.ok(core.includes("W=1n<<85n,degree=5"));core=core.replace("W=1n<<85n,degree=5","W=1n<<92n,degree=6");const create=Function(core+";return makeWideTail")();
function enumerateTwentieth(names, form, model) {
  const marks = [13313n, 39937n, 1238926361552897n,
    93461639715357977769163558199606896584051237541638188580280321n];
  const powers = [2n**3328n, marks[0]**64n, marks[1]**64n,
    marks[2]**8n, marks[3]**2n, 2n**104n];
  const prefix=names.map(BigInt),j=BigInt(form.j),R=13313n,W=39936n;
  const r=k=>R+W*k, q=k=>j*r(k)-1n;
  let a=4194304n,b=4196191n,tips=[31n,223n,607n];
  for(const v of prefix){a*=v+1n;b*=v;tips=tips.filter(p=>(v+1n)%p!==0n);tips.push(v);}
  let A=a,B=b;for(const x of powers){A*=x+1n;B*=x;}
  const M=2n**90n-1n;
  const near=M*A/((B-A)*M-13n*B),raw=a/(b-a);
  const floor=near>raw?near:raw,affine0=q(0n),stride=j*W;
  let lo=BigInt(form.firstK),hi=BigInt(form.lastK);
  if(floor>=affine0){const lower=(floor-affine0)/stride+1n;if(lower>lo)lo=lower;}
  const terms=[];
  if(lo>hi)return {first:String(lo),last:String(hi),maxNext:"0",terms};
  const firstQ=q(lo),D=(B-A)*firstQ-A,upper=13n*B*firstQ/D;
  if(D<=0n||upper>=M||upper>=r(lo)**2n-1n)throw Error("failed source bound");
  if(upper<=firstQ)return {first:String(lo),last:String(hi),maxNext:String(upper),terms};
  const used=tips.filter(x=>j%x===0n),free=tips.filter(x=>j%x!==0n);
  const firstGt=value=>value<affine0?0n:(value-affine0)/stride+1n;
  const lastLe=value=>value<affine0?-1n:(value-affine0)/stride;
  for(const Q of model.candidates(prefix,firstQ+1n,upper)){
    if(used.some(p=>(Q+1n)%p===0n))continue;
    const coeff=b*Q-a*(Q+1n);if(coeff<=0n)continue;
    let l=firstGt(a*(Q+1n)/coeff),h=lastLe(Q-1n);
    const scale=(B-A)*Q-13n*B;
    if(scale>0n){const edge=lastLe(A*Q/scale);if(edge<h)h=edge;}
    if(l<lo)l=lo;if(h>hi)h=hi;if(l>h)continue;
    if(a*(q(l)+1n)*(Q+1n)>=b*q(l)*Q||((B-A)*q(h)-A)*Q>13n*B*q(h)||q(h)>=Q)throw Error("named endpoints");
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
    const small=k=>((B-A)*q(k)-A)*Q(k)<=13n*B*q(k);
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
function run(start,end){const model=create({rank:5,minRRoot:2**56}),out=[];for(let i=start;i<end;i++){const f=forms[i];out.push({index:i,parent:f.parent,j:f.j,...enumerateTwentieth(inputs[f.parent].row,f,model)});}return {start,end,records:out};}
if(require.main===module){const start=Number(process.argv[2]||0),end=Number(process.argv[3]||Math.min(start+25,forms.length));const z=run(start,end),f=path.join(dir,"range-"+String(start).padStart(4,"0")+".json");if(fs.existsSync(f))assert.deepEqual(z,JSON.parse(fs.readFileSync(f)));console.log(JSON.stringify(z));}
module.exports={run,forms};