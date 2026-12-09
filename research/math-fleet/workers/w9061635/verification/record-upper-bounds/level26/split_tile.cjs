"use strict";
const [i0,k0,a0,expected0,leaf0] = process.argv.slice(2);
const bound=4070774294095904263480839343897253903430n;
const ps=[];
for (let n=2;n<=1765;n++){
  let prime=true;
  for(const p of ps){if(p*p>n)break;if(n%p===0){prime=false;break;}}
  if(prime)ps.push(n);
}
if(ps.length!==274)throw Error("prime table");
const bs=ps.map(BigInt),mins=bs.map((p,i)=>{
  const row=[1n];
  for(let k=1;k<=26&&i+k<=bs.length;k++)row.push(row[k-1]*bs[i+k-1]);
  return row;
});
function weight(i,k,rem){
  if(k===0)return Number(rem);
  if(i+k>ps.length||mins[i][k]>rem)return 0;
  let n=0;
  if(k===1){for(let j=i;j<ps.length&&bs[j]<=rem;j++){n+=Number(rem/bs[j]);}return n;}
  for(let j=i;j<=ps.length-k;j++){
    if(mins[j][k]>rem)break;
    n+=weight(j+1,k-1,rem/bs[j]);
  }
  return n;
}
const nodes=[],leaf=Number(leaf0);
function grow(i,k,a,rem,w) {
  let x=-1,y=-1;
  if(w>leaf) {
    if(!k||i>=ps.length)throw Error("heavy terminal");
    const right=weight(i+1,k,rem);
    if(right>w)throw Error("unbalanced counts");
    x=grow(i+1,k-1,a*bs[i],rem/bs[i],w-right);
    y=grow(i+1,k,a,rem,right);
  }
  const id=nodes.length;
  nodes.push([id,i,k,String(a),w,x,y,ps[i]??0]);
  return id;
}
const i=Number(i0),k=Number(k0),a=BigInt(a0),expected=Number(expected0);
if(weight(i,k,bound/a)!==expected)throw Error("frontier weight mismatch");
grow(i,k,a,bound/a,expected);
if(nodes.reduce((s,r)=>s+(r[5]<0?r[4]:0),0)!==expected)throw Error("terminal weight mismatch");
process.stdout.write(nodes.map(row=>row.join(" ")).join("\n")+"\n");
