"use strict";
function geometry(system){
 const D=system.variables.length,rows=system.cells.map(c=>({rhs:2*c.lower-c.terms.reduce((s,t)=>s+t.weight,0)+(c.upper>c.lower?1:0),v:c.terms.slice()}));
 let d=D;for(let j=0;j<rows.length;j++)if(system.cells[j].upper>system.cells[j].lower)rows[j].v.push({literal:++d,weight:-1});
 const cols=Array.from({length:d},()=>({ids:[],w:[],sq:0}));for(let j=0;j<rows.length;j++)for(const t of rows[j].v){const c=cols[t.literal-1];c.ids.push(j);c.w.push(t.weight);c.sq+=t.weight*t.weight;}
 return {rhs:rows.map(r=>r.rhs),cols};
}
function verify(g,y){const z=y.map(BigInt),dot=(ids,w)=>ids.reduce((s,j,i)=>s+z[j]*BigInt(w[i]),0n),abs=v=>v<0n?-v:v;
 const left=g.rhs.reduce((s,w,j)=>s+z[j]*BigInt(w),0n),bound=g.cols.reduce((s,c)=>s+abs(dot(c.ids,c.w)),0n);
 return abs(left)>bound?{left:String(left),bound:String(bound),margin:String(abs(left)-bound)}:null;
}
function separate(system,budget=400){
 const g=geometry(system),{rhs,cols}=g,r=Float64Array.from(rhs),x=new Float64Array(cols.length);let best=0;
 for(let it=0;it<budget;it++){
  let moved=0;for(let j0=0;j0<cols.length;j0++){let j=it%2===0?j0:cols.length-j0-1;const c=cols[j];if(!c.sq)continue;let dot=0;for(let v=0;v<c.w.length;v++)dot+=r[c.ids[v]]*c.w[v];
   const next=Math.max(-1,Math.min(1,x[j]+dot/c.sq)),d=next-x[j];if(!d)continue;
   x[j]=next;moved+=Math.abs(d);for(let v=0;v<c.w.length;v++)r[c.ids[v]]-=d*c.w[v];
  }
  if(it%16===15||moved<1.e-9||it===budget-1){const mx=Math.max(...r.map(Math.abs));if(mx<1.e-8)return {status:'unseparated',iterations:it+1,residual:mx};
   const y=Array.from(r,x=>Math.round(200000*x/mx));let l=0,b=0;for(let j=0;j<rhs.length;j++)l+=rhs[j]*y[j];
   for(const c of cols){let d=0;for(let j=0;j<c.w.length;j++)d+=y[c.ids[j]]*c.w[j];b+=Math.abs(d);}
   best=Math.abs(l)-b;if(best>0){const check=verify(g,y);if(!check)throw Error('incorrect separation');return {status:'excluded',iterations:it+1,y,...check};}if(moved<1.e-9)break;
  }
 }
 return {status:'unseparated',margin:best};
}
module.exports={geometry,verify,separate};