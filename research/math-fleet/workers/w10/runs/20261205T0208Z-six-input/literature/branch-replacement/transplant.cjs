// Transplant raw rational points across a branch change, then try all branch charts.
const fs=require('fs');
const kernel=fs.readFileSync(__dirname+'/../published-dn.cjs','utf8').split("const fs = require('fs');")[0];
const lib=new Function(kernel+'return {Q,q,j,add,neg,sub,mul,div,cmp,sq,exact,V,gcd,lcm,pointadd,cliqueNormalization};')();
const {Q,q,j,add,neg,sub,mul,div,cmp,sq,exact,V,gcd,lcm,pointadd,cliqueNormalization}=lib;
function product(polys){
 let P=[Q(1)];
 for(let [v,u] of polys){let R=Array.from({length:P.length+1},()=>Q(0));for(let i=0;i<P.length;i++){R[i]=add(R[i],mul(P[i],v));R[i+1]=add(R[i+1],mul(P[i],u))}P=R}
 while(P.length&&!P[P.length-1][0])P.pop();return P;
}
function model(A){
 const rs=A.map(a=>div(Q(-1),a)), quartic=A.length===4, pole=rs[0];
 const map=x=>quartic?div(Q(1),sub(x,pole)):x;
 const inverse=x=>quartic?add(pole,div(Q(1),x)):x;
 const terms=quartic?A.map(a=>[a,add(Q(1),mul(a,pole))]):A.map(a=>[Q(1),a]);
 const f=product(terms), L=f.reduce((h,v)=>lcm(h,v[1]),1n), F=f.map(v=>v[0]*(L*L/v[1]));
 const roots=quartic?rs.slice(1).map(map):rs;
 if(F.length!==4||roots.some(r=>V(F,r)[0]))throw Error('cubic modeling');
 const point=x=>{let v=V(F,x),a=exact(v[0]),b=exact(v[1]);return a!==null&&b!==null&&a!==0n?[x,q(a,b)]:null};
 return {F,roots,map,inverse,point};
}
function layer(M,coords,radius){
 let base=coords.map(x=>M.point(x));if(base.some(x=>!x))throw Error('off-curve generator');
 let seen=new Map(),words=0;
 function save(P){if(!P)return;for(let R of [null,...M.roots.map(r=>[r,Q(0)])]){let S=pointadd(M.F,P,R);if(S&&S[1][0])seen.set(j(S[0]),S[0])}}
 function rec(i,k,P,used){if(i===base.length){if(used){words++;save(P)}return}
  rec(i+1,k,P,used);let S=null;for(let m=1;m<=k;m++){S=pointadd(M.F,S,base[i]);rec(i+1,k-m,pointadd(M.F,P,S),true);if(used)rec(i+1,k-m,pointadd(M.F,P,[S[0],neg(S[1])]),true)}
 }
 rec(0,radius,null,false);return {coords:[...seen.values()],words};
}
function run(rows,rOld,rNew,anchorCount){
 let O=new Map(),stats=[];
 for(let r of rows){let old=O.get(r.t);
  if(!old){let M=model(r.A.map(Q));old=layer(M,[0,...r.marks].map(Q),rOld);O.set(r.t,old)}
  for(let v of r.transfers){
   let C=q(...v.C.map(BigInt)),A=r.A.filter(a=>a!==r.removed).map(Q).concat([C]),M=model(A);
   let shared=[...new Map(old.coords.filter(x=>A.every(a=>cmp(x,div(Q(-1),a))!==0)).map(x=>{let u=M.map(x);return [j(u),u]})).values()].filter(x=>M.point(x));
   let base=[0,...v.marks].map(z=>M.map(Q(z)));
   if(!base.every(x=>shared.some(t=>!cmp(x,t))))throw Error('lost transfer');
   let fresh=layer(M,base,rNew);let pool=new Map([...shared,...fresh.coords].map(z=>[j(z),z]));
   if(A.length===4&&M.point(Q(0)))pool.set(j(Q(0)),Q(0));
   let norm=cliqueNormalization(M.roots,[...pool.values()],anchorCount);
   stats.push({t:r.t,c:r.removed,replacement:v.C,old:old.coords.length,shared:shared.length,newPool:fresh.coords.length,total:pool.size,edges:norm.stats.edges,sixCliques:norm.stats.sixCliques,hits:norm.ys});
  }
 }return stats;
}
const exactJSON=(key,value)=>{if(typeof value==='number'&&!Number.isSafeInteger(value))throw Error('supply long integers as decimal strings');return value};
let rows=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(s=>JSON.parse(s,exactJSON));
console.log(j(run(rows,Number(process.argv[3]),Number(process.argv[4]),Number(process.argv[5]||6))));
