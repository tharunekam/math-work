"use strict";

function fieldAndDemand(input) {
  const p=input.prime, b=input.radix, M=input.orientation, radius=input.radius==null?p-1:input.radius;
  if(!Number.isSafeInteger(p)||p<5||p>100000||Array.from({length:Math.floor(Math.sqrt(p))-1},(_,k)=>k+2).some(d=>p%d===0))throw Error("require an odd prime 5..100000");
  if(!Number.isSafeInteger(b)||b<3*p||!Number.isInteger(radius)||radius<0||radius>=p)throw Error("invalid radix or test radius");
  const mod=x=>(x%p+p)%p, code=(x,y,z)=>mod(x)+p*(mod(y)+p*mod(z));
  if(!Array.isArray(M)||M.length!==3||!M.every(r=>Array.isArray(r)&&r.length===3&&r.every(Number.isSafeInteger)))throw Error("orientation must be a 3 by 3 integer matrix");
  const m=M.map(r=>r.map(mod));
  const det=m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);
  if(!mod(det))throw Error("singular orientation");
  const apply=v=>m.map(row=>mod(row.reduce((s,a,i)=>s+a*v[i],0)));
  const native=new Set([0]), g=[];
  for(let t=0;t<p;t++){
    g.push(apply([t,mod(t*t),mod(t*t*t)]));
    native.add(code(...apply([0,0,t])));
  }
  for(const x of g)for(const y of g)native.add(code(x[0]-y[0],x[1]-y[1],x[2]-y[2]));
  const demand=new Set(),bb=BigInt(b);
  for(let z=-radius;z<=radius;z++)for(let y=-radius;y<=radius;y++)for(let x=-radius;x<=radius;x++){
    if(native.has(code(x,y,z)))continue;
    const d=BigInt(x)+bb*(BigInt(y)+bb*BigInt(z));
    if(d>0n)demand.add(d.toString());
  }
  return {p,b,radius,demand};
}
function B3(row) {
  const seen=new Set();
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
    const t=(row[i]+row[j]+row[k]).toString();
    if(seen.has(t))return false;
    seen.add(t);
  }
  return true;
}
function readSite(v){
  if(typeof v==="number"&&!Number.isSafeInteger(v))throw Error("supply large ordinary integers as strings");
  return BigInt(v);
}
function test(input, checkB3=false){
  const {p,b,radius,demand}=fieldAndDemand(input), row=input.sites.map(readSite);
  if(new Set(row.map(String)).size!==row.length)throw Error("repeated input site");
  const left=new Set(demand);
  if(input.witnesses){
    for(const [d,tup] of Object.entries(input.witnesses)){
      if(!demand.has(d))throw Error("unexpected witness displacement");
      if(!Array.isArray(tup)||tup.length!==4||tup.some(i=>!Number.isSafeInteger(i)||i<0||i>=row.length)||new Set(tup).size!==4)throw Error("witness requires four distinct site indices");
      const [i,j,k,l]=tup;
      if(row[i]+row[j]-row[k]-row[l]!==BigInt(d))throw Error("false ordinary signed equality");
      left.delete(d);
    }
  }else{
    const pairs=[];
    for(let i=0;i<row.length;i++)for(let j=0;j<i;j++)pairs.push([row[i]+row[j],i,j]);
    for(let k=0;k<pairs.length&&left.size;k++)for(let l=0;l<k;l++){
      const [x,i,j]=pairs[k],[y,u,v]=pairs[l];
      if(i===u||i===v||j===u||j===v)continue;
      left.delete((x>y?x-y:y-x).toString());
    }
  }
  return {prime:p,radix:b,radius,sites:row.length,required:demand.size,witnessed:demand.size-left.size,full_test:radius===p-1,passes_P:radius===p-1&&left.size===0,parent_B3:checkB3?B3(row):null,first_missing:[...left].slice(0,6)};
}
function examples(){
  const M=[[1,0,0],[0,1,0],[0,0,1]];
  const first={prime:5,radix:15,orientation:M};
  const {demand}=fieldAndDemand(first), ds=[...demand].map(BigInt), cap=ds.reduce((x,y)=>x>y?x:y), stride=7n*cap+1n;
  const sites=[], witnesses={};let place=16n;
  for(const d of ds){
    const A=place,B=16n*place,C=256n*place,S=4096n*place,i=sites.length;
    sites.push(stride*(S+A),stride*(S+B),stride*(S+C),stride*(S+A+B-C)-d);
    witnesses[d.toString()]=[i,i+1,i+2,i+3];place*=65536n;
  }
  const whole=test({...first,sites,witnesses});
  if(!whole.passes_P||!B3(sites.slice(0,24)))throw Error("positive certificate failed");
  const p=13,b=9*p,curve=Array.from({length:p},(_,i)=>i+b*(i*i%p)+b*b*(i*i*i%p));
  const incomplete=test({prime:p,radix:b,orientation:M,sites:curve},true);
  if(incomplete.passes_P||!incomplete.parent_B3)throw Error("negative control failed");
  const partial=test({prime:p,radix:b,orientation:M,sites:curve,radius:1},true);
  if(partial.full_test||partial.passes_P)throw Error("partial test marked global");
  const damaged={...witnesses};delete damaged[ds[0].toString()];
  if(test({...first,sites,witnesses:damaged}).passes_P)throw Error("incomplete certificate accepted");
  return {synthetic_full:whole,first_six_gadgets_ordinary_B3:true,unlifted_negative_control:incomplete,partial_control:partial};
}
if(typeof process!=="undefined"&&process.argv[2]){
  const input=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"));
  console.log(JSON.stringify(test(input,process.argv.includes("--check-b3")),null,2));
}else console.log(JSON.stringify(examples(),null,2));
