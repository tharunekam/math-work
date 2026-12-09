'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const {numberField,grounding}=require('./number-field.js');
const {chart}=require('../rigid-three-physical/seven-prime.js');
const {support}=require('../rigid-four-physical/full-support.js'),{grade}=require('../rigid-three-physical/seven-prime-grade.js');
const gcd=(a,b)=>b?gcd(b,a%b):a,phis=[null,[-1,1]];
function parseExact(text){return JSON.parse(text.replace(/"(?:\\.|[^"\\])*"|-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+\-]?\d+)?/g,t=>{if(!/^-?\d+$/.test(t))return t;const n=BigInt(t);return n>9007199254740991n||n< -9007199254740991n?'"'+t+'"':t;}));}
function cyclotomic(n){
 function exact(a,b){const out=Array(a.length-b.length+1).fill(0n);for(let i=out.length-1;i>=0;i--){let c=a[i+b.length-1];out[i]=c;for(let j=0;j<b.length;j++)a[i+j]-=c*b[j];}
  assert(a.every(q=>q===0n));return out;}
 for(let k=phis.length;k<=n;k++){let f=Array(k+1).fill(0n);f[0]=-1n;f[k]=1n;for(let d=1;d<k;d++)if(!(k%d))f=exact(f,phis[d].map(BigInt));phis.push(f.map(t=>{const v=Number(t);assert(Number.isSafeInteger(v));return v;}));}
 return phis[n];
}
function detect(q){if(q.at(-1)!==1||Math.abs(q[0])!==1)return null;const k=q.join();for(let i=1;i<=Math.min(1000,2*(q.length-1)**2+4);i++)if(cyclotomic(i).join()===k)return i;return null;}
function model(M,h,T,W,K){const x=[K.Z,...M.pins.map(([i,j])=>K.mul(K.pow(T,i),K.pow(W,j)))],pinPoints=x.map((q,i)=>i?[q,K.div(K.O,q)]:[q,q]);
 const PR=grounding(h,K);return {torsion:1,ground:K,pinPoints,primes:()=>PR};}
function check(m,M,name,h,k,replace){
 const phase=[];
 if(M.torsion<3){const K=numberField(h);phase.push({binding:'rational marked phase',M:model(M,h,K.T,K.F(M.torsion===1?1:-1),K)});}
 else if(k){
  const L=M.torsion*k/gcd(M.torsion,k),f=cyclotomic(L);const K=numberField(f);
  for(let a=1;a<M.torsion;a++)if(gcd(a,M.torsion)===1)phase.push({binding:{primitiveOrder:L,angularPower:L/k,pinPower:a*L/M.torsion},
      M:model(M,f,K.pow(K.T,L/k),K.pow(K.T,a*L/M.torsion),K)});
 }else if(replace){
  for(const r of replace){const K=numberField(r.p),read=a=>a.reduceRight((v,z)=>{const [u,d]=String(z).includes('/')?String(z).split('/'):[String(z),'1'];return K.add(K.mul(v,K.T),K.fromCoefficients([BigInt(u)],BigInt(d)));},K.Z);
    phase.push({binding:r,M:model(M,r.p,read(r.t),read(r.w),K)});
  }
 }else return {h,requiresPrimitiveField:true};
 const out=[];
 for(const item of phase){const G=item.M.ground,P=item.M.pinPoints,H=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
  const d=G.mul(G.sub(P[i][0],P[j][0]),G.sub(P[i][1],P[j][1]));if(!H.some(t=>G.zero(G.sub(t,d))))H.push(d);}
  if(H.length!==4||H.some(G.zero)){out.push({binding:item.binding,pinDegeneracy:true});continue;}
  const c=chart(item.M,name,null);
  if(c.H.length!==8||c.allBad){out.push({binding:item.binding,markedColors:c.H.length,markedDegenerate:c.allBad});continue;}
  const q=JSON.parse(JSON.stringify(support(m,item.M,name,16))),g=grade(item.M,q);out.push({binding:item.binding,projection:q,grade:g});
 }
 return {h,components:out,unresolved:out.reduce((s,r)=>s+(r.grade?.unresolved||0),0)};
}
module.exports={check,detect,cyclotomic,parseExact};
if(require.main===module){const m=Number(process.argv[2]),c=process.argv[3],f='angular-'+m+'-'+c+'.json',z=parseExact(fs.readFileSync(f,'utf8')),M=JSON.parse(fs.readFileSync('../center-four-rim/low-angular-models.json'))[m];
 if(z.positiveDimensionalCandidate)throw Error('angular projection has an open generic curve');
 const j='primitive-'+m+'-'+c+'.json',parts=fs.existsSync(j)?parseExact(fs.readFileSync(j,'utf8')):{};
 const rows=z.firstCoordinate.map(h=>check(m,M,c,h,detect(h),parts[h.join(',')]));
 fs.writeFileSync('joined-'+m+'-'+c+'.json',JSON.stringify(rows)+'\n');
 console.log(m,c,rows.length,rows.filter(r=>r.requiresPrimitiveField).length,rows.reduce((s,r)=>s+(r.unresolved||0),0));}
