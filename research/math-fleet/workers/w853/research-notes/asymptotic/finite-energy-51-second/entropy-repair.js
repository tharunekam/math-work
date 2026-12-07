"use strict";
const U=10000000n,J=1000000000n;
const ceil=(a,b)=>(a+b-1n)/b;
function fraction(r,d){if(r<0n||r>d)throw Error("infeasible cut");return [30n*d**4n+10n*r*d**3n+5n*r*r*d*d+3n*r**3n*d+12n*r**4n,60n*d**4n];}
function factorCharge(squares,worst,den){const d=BigInt(den),[v,w]=fraction(BigInt(worst),d);return ceil(J*BigInt(squares)*v,U*d*w);}
function charged(a,D,high,k,cols,E,m,mark,coupled=null){
 const g=a.groups.length,n=a.n,mn=Math.max(0,-Math.min(...cols.map(j=>E[j][0]))),mx=Math.max(...cols.map(j=>E[j][1])),squares=cols.reduce((s,j)=>s+BigInt(E[j][2])**2n,0n),candidates=[];
 if(m>0&&mn<=m)candidates.push(factorCharge(squares,mn,m));
 if(coupled!==null&&m>0&&mn<=m)candidates.push(factorCharge(coupled,mn,m));
 const spread=mx+mn;if(mark>0&&spread<=mark)candidates.push(factorCharge(squares,spread,mark));
 // A group-independent row repair is feasible whenever every negative column
 // defect fits within its share of the entrywise lower rounding.
 if(coupled!==null&&mark>0&&spread<=mark)candidates.push(factorCharge(coupled,spread,mark));
 const lo=Array.from({length:n},(_,i)=>cols.map(j=>BigInt(a.all[g*i+k][0])*BigInt(a.w[j])*BigInt(D.lo[Math.abs(i-j)])/BigInt(high[i][k])));
 const seed=lo.map(row=>row.reduce((s,x)=>x<s?x:s)),proposals=[seed];
 const harm=lo.map(row=>{if(row.some(x=>!x))return 0n;let q=0;for(let h=0;h<cols.length;h++)q+=E[cols[h]][2]**2/Number(row[h]);return q>0?BigInt(Math.round(1e14/q)):1n;});proposals.push(harm);
 for(const w of proposals){
  const sum=w.reduce((s,x)=>s+x,0n);if(!sum)continue;let loss=0n,ok=true;
  for(let h=0;h<cols.length&&ok;h++){
   const [l,v]=E[cols[h]],neg=BigInt(Math.max(0,-l)),pos=BigInt(Math.max(0,v));let down=0n,up=0n;
   for(let i=0;i<n;i++)if(w[i]){
    const p=lo[i][h],r=w[i]*neg,d=sum*p;if(!d||r>d){ok=false;break;}
    const [x,y]=fraction(r,d),pden=U*sum*sum*p,wn=J*w[i]*w[i];
    down+=ceil(wn*neg*neg*x,pden*y);
    up+=ceil(wn*pos*pos,2n*pden);
   }loss+=down>up?down:up;
  }
  if(ok)candidates.push(loss);
 }
 return candidates.length?Number(candidates.reduce((s,x)=>x<s?x:s)):null;
}
module.exports={charged,fraction};
