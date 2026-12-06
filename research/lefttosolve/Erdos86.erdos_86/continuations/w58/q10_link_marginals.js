'use strict';

// An integer witness for a finite Q10 local-statistics relaxation.
// The tables below count one directed incidence per endpoint. They are
// not an adjacency list, a SAT assignment, or a graph on the cube.

const types=[
  {id:'L2',d:2,b:9,h:6,w:292}, {id:'L3',d:3,b:9,h:6,w:72},
  {id:'L4',d:4,b:9,h:6,w:61},  {id:'H2',d:2,b:12,h:7,w:12},
  {id:'X6',d:6,b:0,h:0,w:144}, {id:'X8',d:8,b:0,h:0,w:32}
];
const upper={
 R:[[0,4,560],[0,5,24],[1,1,144],[1,2,72],[2,2,136],[2,3,12],[2,5,24],
    [3,4,12],[4,4,84],[4,5,208]],
 M:[[0,0,918],[0,1,468],[0,2,366],[0,4,576],[0,5,8],[1,3,12],[1,5,24],
    [3,3,72],[3,5,12],[5,5,20]],
 B:[[0,0,2628],[1,1,558],[1,2,90],[2,2,459],[3,3,144]]
};
let assertions=0;
function check(h,msg){assertions++;if(!h)throw Error(msg);}
const N=types.length,idx=types.map((_,i)=>i);
const sum=f=>idx.reduce((a,i)=>a+f(i),0);
function matrix(rows,label){
 const m=Array.from({length:N},()=>Array(N).fill(0));
 for(const [i,j,v]of rows){
  check(i>=0&&i<=j&&j<N&&Number.isSafeInteger(v)&&v>0&&m[i][j]===0,label+' input');
  m[i][j]=m[j][i]=v;
 }
 return m;
}
const R=matrix(upper.R,'R'),M=matrix(upper.M,'M'),B=matrix(upper.B,'B');
const S=i=>types[i].b!==0, t=i=>2*types[i].d-10;
const low=i=>S(i)&&types[i].h===6, high=i=>S(i)&&!low(i);
const row=(m,i,fn)=>sum(j=>m[i][j]*fn(j));
const W=sum(i=>types[i].w),wS=sum(i=>S(i)?types[i].w:0);
const exit=[],stats=[];
for(const i of idx){
 const a=types[i],d=a.d,w=a.w,b=a.b;
 check(row(R,i,()=>1)===d*w,a.id+' retained degree');
 check(row(M,i,()=>1)===(10-d)*w,a.id+' omitted degree');
 check(row(B,i,()=>1)===b*w,a.id+' diagonal degree');
 check(row(R,i,j=>types[j].b)-row(M,i,j=>types[j].b)===row(B,i,t),a.id+' A b = B t');
 check(row(R,i,t)-row(M,i,t)===(10+2*b)*w,a.id+' A t = 10 + 2b');
 check(row(R,i,j=>types[j].d-1)>=(10-d)*w,a.id+' detour capacity');
 check(row(R,i,j=>Number(types[j].d>=1+Math.ceil((10-d)/d)))>=w,a.id+' large detour class');
 const rOut=row(R,i,j=>Number(!S(j))),mOut=row(M,i,j=>Number(!S(j)));
 exit[i]=rOut-mOut;
 if(b){
  check(row(M,i,j=>Number(S(j)))>=a.h*w,a.id+' all used directions enter S');
  check(2<=d&&d+a.h<=10,a.id+' active axis degree bound');
  check(b===(low(i)?9:12),a.id+' chosen link type');
  if(d===2)check(row(R,i,j=>Number(types[j].d<4))===0,a.id+' two proper detour classes');
  if(d===4||high(i))check(exit[i]>=0,a.id+' nonnegative exterior imbalance');
  else check(exit[i]>=-w,a.id+' one possible excess omission outside');
  if(high(i))check(exit[i]+R[i][2]>=w,a.id+' positive exterior imbalance or a degree-four K33 neighbor');
 }
 stats.push({type:a.id,population:w,retainedExit:rOut,omittedExit:mOut,
   signedExit:exit[i],Ab:row(R,i,j=>types[j].b)-row(M,i,j=>types[j].b),
   At:row(R,i,t)-row(M,i,t)});
}
check(sum(i=>types[i].b*exit[i])===0,'weighted exterior cancellation');
check(5*sum(i=>low(i)?types[i].w:0)>=wS,'one-fifth K33 share');
check(4*wS<=7*(types[0].w+types[1].w)+20*types[2].w,'refined K33 transport');
check(sum(i=>types[i].w*t(i)**2)===10*W+2*sum(i=>types[i].w*types[i].b),
 'unrestricted signed second moment');
check(sum(i=>types[i].w*types[i].d*(types[i].d-1))>=2*sum(i=>types[i].w*(10-types[i].d)),
 'distinct two-path demand of detours');
const bb=idx.map(i=>row(B,i,j=>types[j].b));
const normB=sum(i=>types[i].w*types[i].b**2), bBb=sum(i=>types[i].b*bb[i]);
check(sum(i=>bb[i])===normB,'B-degree weight identity');
const lhs=sum(i=>bb[i]*t(i)**2),rhs=10*normB+2*bBb;
check(lhs>=rhs,'B-row Cauchy / exact signed-square energy');
check(bBb>=9*normB,'minimum-degree energy on B');
const degree2Weight=sum(i=>types[i].d===2?bb[i]:0);
check(5*degree2Weight>=3*normB,'weighted degree-two fraction');
check(755*sum(i=>S(i)&&types[i].d===2?types[i].w:0)>=243*wS,'unweighted degree-two fraction');
// Exact lower Jensen direction: sum_i (sum_{x in type i} Bt_x)^2 / w_i
// cannot exceed ||Bt||^2; clear all denominators with their product.
const denominator=types.reduce((a,t)=>a*BigInt(t.w),1n);
const lowerNumerator=stats.reduce((a,t)=>a+BigInt(t.Ab)**2n*(denominator/BigInt(t.population)),0n);
check(lowerNumerator<=BigInt(rhs)*denominator,'conditional-mean lower energy');
const l3ExteriorOmissions=row(M,1,j=>Number(!S(j))),l3HighOmissions=M[1][3];
// Deliberately outside the relaxation: modulo two, Ab=Bt holds at EACH
// vertex, not just after summing over types. The small witness provably
// cannot satisfy this stronger local constraint; see the accompanying note.
check(l3ExteriorOmissions>l3HighOmissions,'explicit missing per-vertex parity obstruction');
const rows=upper;
process.stdout.write(JSON.stringify({
 scope:'exact feasible pair-marginal relaxation; no cube realization or global-Q10 conclusion',
 populations:types,upperTriangularDirectedIncidences:rows,checkedIntegerAssertions:assertions,
 totalPopulation:W,emptySupport:wS,perType:stats,energy:{jensenLeft:lhs,energyRight:rhs,
 jensenSlack:lhs-rhs,normB,bBb,weightedDegreeTwo:degree2Weight},strongerVertexParityObstruction:{type:'L3',exteriorOmissions:l3ExteriorOmissions,highOmissions:l3HighOmissions},kernelChecked:false
},null,2)+'\n');
