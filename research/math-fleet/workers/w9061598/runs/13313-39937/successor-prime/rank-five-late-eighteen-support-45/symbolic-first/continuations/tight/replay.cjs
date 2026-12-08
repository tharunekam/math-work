"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");const dir=__dirname,par=path.resolve(dir,".."),get=f=>JSON.parse(fs.readFileSync(f,"utf8")),root=path.resolve(par,"../../..");const {inputs}=require("../../../finite-replay.cjs");
function trimLateForm(names,input,model,memo){
 const powers=[2n**3328n,13313n**64n,39937n**64n,1238926361552897n**8n,93461639715357977769163558199606896584051237541638188580280321n**2n,2n**104n];
 let A=4194304n,B=4196191n;for(const x of [...names.map(BigInt),...powers]){A*=x+1n;B*=x;}
 const j=BigInt(input.j),K=10n**26n,r=k=>13313n+39936n*k,q=k=>j*r(k)-1n,ceil=(x,y)=>(x+y-1n)/y;
 function upper(Q){const shift=BigInt(Math.max(0,Q.toString(2).length-4)),T=(Q>>shift)<<shift,key=String(input.parent)+'/'+T;if(!memo.has(key))memo.set(key,model.bound(names,T).upper+ceil(K,T)+ceil(K,T-1n));return [T,memo.get(key)];}
 const lower=v=>K*((B-A)*v-A)/(B*v),out=[];
 for(const [kind,val,lo,hi] of input.terms){const v=BigInt(val),first=BigInt(lo),last=BigInt(hi),p=k=>kind==='named'?v:kind==='sibling'?v*r(k)-1n:v*q(k)-1n;
  const fails=k=>lower(q(k))>upper(p(k))[1];let edge=last;
  if(fails(first))edge=first-1n;
  else if(fails(last)){if(kind==='named'){const U=upper(v)[1],d=K*(B-A)-(U+1n)*B;if(d<=0n)throw Error('named arithmetic');const q0=ceil(K*A,d);edge=ceil(ceil(q0+1n,j)-13313n,39936n)-1n;}
   else{let a=first,b=last;for(let it=0;it<18&&a+1n<b;it++){const m=(a+b)/2n;if(fails(m))b=m;else a=m;}edge=b-1n;}}
  if(edge<last){const witness=edge+1n,[T,U]=upper(p(witness)),L=lower(q(witness));if(edge<first-1n||L<=U||T>p(witness))throw Error('invalid separated witness');out.push([kind,val,lo,hi,String(edge),String(T),String(U),String(L)]);}
  else out.push([kind,val,lo,hi,hi]);
 }
 return {index:input.index,parent:input.parent,j:input.j,records:out};
}
function classify(file){const core=fs.readFileSync(path.join(root,"wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0].replace("const rFloor=1n<<48n","const rFloor=1n<<52n").replace("W=1n<<85n,degree=5","W=1n<<92n,degree=6");const model=Function(core+";return makeWideTail")()({rank:5,minRRoot:2**56}),memo=new Map(),s=get(path.join(par,file));return {start:s.start,end:s.end,records:s.records.map(z=>trimLateForm(inputs[z.parent].row,z,model,memo))};}
if(require.main===module){const f=process.argv[2],z=classify(f);assert.deepEqual(z,get(path.join(dir,f)));console.log("Verified",z.start,z.end);}
module.exports={trimLateForm,classify};
