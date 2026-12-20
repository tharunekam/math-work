// Exact necessary relaxation for q=85,D=45; original model W102.
// No geometric existence conclusion. F_i symmetric, sorted.
const rows=new Map();
const mass9=new Set(["9","3,6","3,3,3","1,1,1,2,2,2","1,1,1,1,1,1,1,1,1"]);
function valid(m,F){
  m=m.filter(x=>x>0).sort((a,b)=>a-b);
  if(F<=6)return m.every(x=>x%3===0);
  if(F===9)return mass9.has(m.join(","));
  if(F===12){
    const r=m.map(x=>x%3).filter(Boolean).sort((a,b)=>a-b);
    const N=r.reduce((s,x)=>s+x,0);
    return N===0||(N===9&&mass9.has(r.join(",")))||(N===12&&r.filter(x=>x===2).length<=4);
  }
  return true;
}
for(let U=0;U<=5;U++)for(let Fs=3;Fs<=27-3*U;Fs+=3){
 const Ft=27-3*U-Fs;if(Ft<Fs)continue;
 for(let xs=0;2*xs<=Fs-2;xs++)for(let xt=0;2*xt<=Ft-2;xt++){
 const ys=Fs-2-2*xs,yt=Ft-2-2*xt,c=[];
 for(const [n,g,h,b] of [[xs,2,0,2],[ys,1,0,1],[xt,0,2,2],[yt,0,1,1],[2,0,0,2],[Math.min(U,2),0,0,3],[2,0,0,0]])
   for(let z=0;z<n;z++)c.push([g,h,b]);
 for(let i=0;i<c.length;i++)for(let j=i;j<c.length;j++){
  const e=c.map((_,k)=>+(k===i)+ +(k===j));
  if(!valid(c.map((v,k)=>v[0]+e[k]),Fs)||!valid(c.map((v,k)=>v[1]+e[k]),Ft))continue;
  const M=126+9*U+3*(xs+xt)+c.reduce((s,v,k)=>s+3*(e[k]*e[k]+2*v[2]*e[k]-3*e[k])/2,0);
  if(M<180||(M-180)%9)continue;
  const residual=c.flatMap((v,k)=>e[k]?[ [...v,e[k]] ]:[]).sort((a,b)=>a.join(",").localeCompare(b.join(",")));
  const O=U+ys+yt+c.reduce((s,v,k)=>s+((v[2]+e[k])%2)-(v[2]%2),0);
  const row={U,Fs,Ft,xs,ys,xt,yt,residual,linePairs:(M-180)/9,oddSupport:O};
  rows.set(JSON.stringify(row),row);
 }
 }
}
const result=[...rows.values()].sort((a,b)=>a.U-b.U||a.xs-b.xs);
if(result.length!==3||result.some(r=>r.linePairs!==0)||result.filter(r=>r.oddSupport===5).length!==1||result.filter(r=>r.oddSupport===9).length!==2)throw Error(JSON.stringify(result));
// Independently enumerate even projective words and the all-even lines for a 5-point basis.
const V=[];for(let i=1;i<243;i++){let v=Array.from({length:5},(_,j)=>Math.floor(i/3**j)%3);if(v.find(Boolean)===1)V.push(v);}
const wt=v=>v.filter(Boolean).length, norm=v=>{let a=v.find(Boolean);return v.map(x=>a*x%3).join("");};
const S=V.filter(v=>wt(v)%2===0), lines=new Map();
for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){
 const a=S[i],b=S[j],c=a.map((x,k)=>(x+b[k])%3),d=a.map((x,k)=>(x+2*b[k])%3);
 if(wt(c)%2||wt(d)%2)continue;
 const key=[a,b,c,d].map(norm).sort().join("|");
 lines.set(key,[a,b,c,d].map(wt).sort((x,y)=>x-y).join(","));
}
const hist={};for(const v of lines.values())hist[v]=(hist[v]||0)+1;
if(S.length!==60||S.filter(v=>wt(v)===2).length!==20||Object.keys(hist).length!==1||!hist["2,2,4,4"])throw Error("parity certificate failed");
console.log(JSON.stringify({result,evenPoints:S.length,weight2:S.filter(v=>wt(v)===2).length,lineHistogram:hist},null,2));
