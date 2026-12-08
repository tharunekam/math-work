'use strict';
const {modelZeroPencil}=require('../high-model-zero/pencil.js');
const {section,chords}=require('../five-circular-high-direct-tori.js');
const {onlyNondegenerate}=require('../six-higher-model-three-step-projection.js');
const {primitiveMat}=require('../six-higher-model-nine-projection.js');
const {modularFactors}=require('../five-circular-seven-ap-supports.js');
function sixRecordBank(model,swap=false) {
 const pins=model.P.map(v=>swap?[v[1],v[0]]:v.slice(0,2)),axes=new Map(),H=[];
 for(let i=0;i<5;i++)for(let j=0;j<i;j++){
  let [a,b]=pins[i].map((x,k)=>x-pins[j][k]);if(a<0||(!a&&b<0)){a=-a;b=-b;}
  if(!H.some(w=>w[0]===a&&w[1]===b))H.push([a,b]);
  const e=pins[i].map((x,k)=>x+pins[j][k]);axes.set(e.join(),e);
 }
 if(H.length!==6)throw Error('expected six intrinsic chords');
 const K=modelZeroPencil({H}),{m,one,D,add,sub,mul,rect}=K,Z=pins.map(p=>m(...p)),B=pins.map(([a,b])=>m(-a,-b)),A=[...axes.values()],oldGuard=D.slice();
 const torus={d:2,h:1,P:pins.map(p=>[...p,0])};
 for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)for(const sec of section(torus,[...A[i].map((v,k)=>v-A[j][k]),0]))if(chords(sec)?.length===6)throw Error('an additional pair of bisectors merges');
 for(let i=0;i<6;i++)for(let j=0;j<i;j++)oldGuard.push(sub(D[i],D[j]));
 const ts=A.map(e=>m(...e)),groups=A.map(([a,b])=>{const g=[];for(let i=0;i<5;i++)if(!g.some(j=>pins[i][0]+pins[j][0]===a&&pins[i][1]+pins[j][1]===b))g.push(i);return g;});
 const records=[];
 for(let i=0;i<3;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<5;k++)for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++)if(a!==b&&b!==c&&a!==c)records.push([0,i,j,k,a,b,c]);
 for(let l=0;l<A.length;l++){const gs=groups[l];if(gs.length<4)continue;for(let i=0;i<gs.length;i++)for(let j=i+1;j<gs.length;j++)for(let a=0;a<6;a++)for(let b=0;b<6;b++)if(a!==b)records.push([1,l,i,j,a,b]);}
 function build(w){
  let X,Y,den,selected,skipped,axial=Boolean(w[0]),known,ax;
  if(!axial){
   const [,i,j,k,a,b,c]=w,T=sub(B[j],B[i]),U=sub(Z[j],Z[i]),V=sub(B[k],B[i]),W=sub(Z[k],Z[i]),E=sub(D[a],D[b]),F=sub(D[a],D[c]);
   den=sub(mul(T,W),mul(U,V));X=sub(mul(E,W),mul(U,F));Y=sub(mul(T,F),mul(V,E));selected=i;known=a;skipped=Array.from({length:k},(_,n)=>n).filter(v=>v!==i&&v!==j);
  }else{
   const [,l,g,h,a,b]=w,i=groups[l][g],j=groups[l][h],s=v=>add(Z[v],mul(ts[l],B[v]));ax=l;
   den=sub(s(j),s(i));Y=sub(D[a],D[b]);X=mul(ts[l],Y);selected=i;known=a;skipped=groups[l].slice(0,h).filter(v=>v!==i);
  }
  const ds=mul(den,den),sp=i=>mul(sub(X,mul(den,Z[i])),sub(Y,mul(den,B[i]))),test=(i,j)=>sub(sp(i),mul(ds,D[j]));
  const r=test(selected,known),guards=[...oldGuard,den,sub(mul(X,Y),ds),...(axial?[Y]:ts.map(t=>sub(X,mul(t,Y))))];
  for(const i of skipped)for(let a=0;a<6;a++)guards.push(test(i,a));
  return {r,guards,coord:[X,Y,den],ax};
 }
 function stripped(id){const w=build(records[id]);if(w.guards.some(q=>!q.size))return [];
  if(!w.r.size)throw Error('identically zero admissible norm');
  return onlyNondegenerate(rect(w.r),w.guards.map(rect));
 }
 return {K,pins,groups,records,build,stripped,weakAxes:groups.filter(g=>g.length<4).length};
}
function sixPencilResidues(B,first,count,at=37){
 const result=[],prime=65521n,x=BigInt(at);
 for(let id=first;id<Math.min(first+count,B.records.length);id++){
  const m=B.stripped(id);if(m.length<=1)continue;
  const rows=primitiveMat(m).rows;if(rows.length<=1)continue;
  const spec=rows.map(p=>{let a=0n;for(let j=p.length-1;j>=0;j--)a=(a*x+p[j])%prime;return (a+prime)%prime;});
  if(!spec.at(-1)){result.push({id,wild:true});continue;}
  const factors=modularFactors(spec);if(factors===null)throw Error('preserved modular degree');result.push({id,factors});
 }
 return {first,count,records:B.records.length,at,result};
}
module.exports={sixRecordBank,sixPencilResidues};
if(require.main===module){const m=require('./cover-6.json').terminal[Number(process.argv[2])],B=sixRecordBank(m,process.argv.includes('--swap'));console.log(JSON.stringify(sixPencilResidues(B,Number(process.argv[3]),Number(process.argv[4]))));}
