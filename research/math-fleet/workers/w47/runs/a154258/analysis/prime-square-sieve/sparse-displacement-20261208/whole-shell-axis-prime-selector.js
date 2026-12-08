"use strict";
function axisSetup(root){
 const m=BigInt(root.m),square=m*m,bound=2n*m,f=[0n,1n],P=[];
 while(f.at(-1)<=square)f.push(f.at(-1)+f.at(-2));
 const small=new Uint8Array(5001);
 for(let i=2;i<small.length;i++)if(!small[i]){if(i>2)P.push(i);for(let j=i*i;j<small.length;j+=i)small[j]=1;}
 const sm=P.map(p=>Number(square%BigInt(p))),ord=f.map(v=>P.map(p=>Number(v%BigInt(p)))),ss=ord.map(v=>v.map((a,j)=>a*a%P[j]));
 function strong(n,b){
  let t=n-1n,h=0n;while(!(t&1n)){t>>=1n;h++;}
  let v=1n,a=BigInt(b);for(;t;t>>=1n,a=a*a%n)if(t&1n)v=v*a%n;
  if(v===1n||v===n-1n)return true;for(let j=1n;j<h;j++){v=v*v%n;if(v===n-1n)return true;}return false;
 }
 function axes(squared,begin,end){
  const values=squared?f.map(x=>x*x):f,mods=squared?ss:ord,last=values.findIndex(v=>v>square/2n),max=values.findIndex(v=>v>bound),rows=[];
  for(let idx=begin;idx<Math.min(end,max);idx++){
   let alternatives=Array.from({length:last-2},(_,j)=>j+2).filter(i=>i!==idx&&((f[i]^f[idx])&1n)===0n);
   alternatives.sort((a,b)=>{let x=values[a]-values[idx],y=values[b]-values[idx];x=x<0n?-x:x;y=y<0n?-y:y;return x<y?-1:x>y?1:0;});
   const res=sm.map((z,k)=>(z+mods[idx][k])%P[k]);let tests=0,hit=null;
   for(const alt of alternatives){let ok=true;for(let k=0;k<P.length;k++)if(res[k]===mods[alt][k]){ok=false;break;}if(!ok)continue;
    const D=values[alt]-values[idx],p=square-D;tests++;if(D===0n||p<3n||!(p&1n))throw Error("axis arithmetic");
    if(!strong(p,2)||!strong(p,3)||!strong(p,5))continue;
    hit={alternative:alt,D:String(D),p:String(p)};break;
   }
   rows.push({coordinate:squared?"squared":"ordinary",idx,available:alternatives.length,strong_tests:tests,hit});
  }
  return rows;
 }
 return {axes,ordinary_end:f.findIndex(v=>v>bound),squared_end:f.findIndex(v=>v*v>bound)};
}
if(typeof module!=="undefined")module.exports={axisSetup};
