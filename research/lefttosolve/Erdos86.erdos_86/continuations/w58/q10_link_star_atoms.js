'use strict';

// A finite star-marginal witness, NOT a cube graph. All single-root rows
// have integer entries; atom weights are an arbitrary common scaling.
const types = [[2,9,6],[3,9,6],[4,9,6],[2,12,7],[6,0,0],[8,0,0]];
const atoms = [{"w":12453678,"i":0,"r":[0,0,0,0,1,1],"m":[3,0,3,0,2,0],"b":[7,0,0,2,0,0]},{"w":17706240,"i":0,"r":[0,0,1,0,1,0],"m":[5,0,0,1,1,1],"b":[3,3,0,3,0,0]},{"w":4268439,"i":0,"r":[0,0,0,0,2,0],"m":[6,0,0,0,0,2],"b":[9,0,0,0,0,0]},{"w":273856896,"i":0,"r":[0,0,0,0,2,0],"m":[2,4,0,0,2,0],"b":[9,0,0,0,0,0]},{"w":6554116,"i":0,"r":[0,0,0,0,2,0],"m":[4,0,2,0,2,0],"b":[0,0,0,9,0,0]},{"w":13420727,"i":0,"r":[0,0,0,0,2,0],"m":[4,0,2,0,2,0],"b":[9,0,0,0,0,0]},{"w":801360,"i":1,"r":[0,2,0,0,0,1],"m":[0,0,0,6,0,1],"b":[1,0,0,8,0,0]},{"w":12655602,"i":1,"r":[0,2,0,0,0,1],"m":[6,0,0,0,0,1],"b":[0,9,0,0,0,0]},{"w":9802080,"i":1,"r":[0,2,0,0,0,1],"m":[6,0,0,0,0,1],"b":[4,1,4,0,0,0]},{"w":1456560,"i":1,"r":[0,2,0,0,1,0],"m":[0,0,0,6,1,0],"b":[9,0,0,0,0,0]},{"w":160113582,"i":1,"r":[0,2,0,0,1,0],"m":[6,0,0,0,1,0],"b":[0,9,0,0,0,0]},{"w":1474560,"i":2,"r":[2,0,0,0,2,0],"m":[0,0,0,6,0,0],"b":[0,0,0,9,0,0]},{"w":11335680,"i":2,"r":[1,0,1,1,0,1],"m":[6,0,0,0,0,0],"b":[0,3,6,0,0,0]},{"w":743040,"i":2,"r":[0,0,1,2,0,1],"m":[1,0,0,5,0,0],"b":[0,7,1,1,0,0]},{"w":1710720,"i":2,"r":[2,0,1,0,0,1],"m":[5,0,0,1,0,0],"b":[0,0,6,3,0,0]},{"w":725760,"i":3,"r":[0,0,0,0,2,0],"m":[1,1,2,3,1,0],"b":[12,0,0,0,0,0]},{"w":6410880,"i":3,"r":[0,0,1,0,1,0],"m":[0,1,0,6,0,1],"b":[12,0,0,0,0,0]},{"w":4245120,"i":3,"r":[0,0,1,0,0,1],"m":[4,1,2,0,1,0],"b":[7,1,4,0,0,0]},{"w":2165760,"i":3,"r":[0,0,1,0,0,1],"m":[0,1,2,4,1,0],"b":[10,1,1,0,0,0]},{"w":1784160,"i":4,"r":[0,3,1,1,0,1],"m":[0,0,0,4,0,0],"b":[0,0,0,0,0,0]},{"w":52793034,"i":4,"r":[3,0,0,0,0,3],"m":[0,3,0,0,1,0],"b":[0,0,0,0,0,0]},{"w":2026080,"i":4,"r":[0,0,0,3,3,0],"m":[3,1,0,0,0,0],"b":[0,0,0,0,0,0]},{"w":155993724,"i":4,"r":[3,1,0,0,1,1],"m":[4,0,0,0,0,0],"b":[0,0,0,0,0,0]},{"w":74646,"i":4,"r":[0,3,0,0,2,1],"m":[3,0,0,0,0,1],"b":[0,0,0,0,0,0]},{"w":388320,"i":4,"r":[0,0,3,0,3,0],"m":[0,3,0,0,1,0],"b":[0,0,0,0,0,0]},{"w":2984076,"i":5,"r":[2,0,0,0,6,0],"m":[1,1,0,0,0,0],"b":[0,0,0,0,0,0]},{"w":23259042,"i":5,"r":[0,1,0,0,7,0],"m":[1,0,0,0,0,1],"b":[0,0,0,0,0,0]},{"w":13789440,"i":5,"r":[0,0,1,0,7,0],"m":[0,1,0,0,0,1],"b":[0,0,0,0,0,0]},{"w":6410880,"i":5,"r":[1,0,0,1,6,0],"m":[0,1,0,1,0,0],"b":[0,0,0,0,0,0]},{"w":74646,"i":5,"r":[1,0,0,0,7,0],"m":[0,1,0,0,1,0],"b":[0,0,0,0,0,0]}];
let checked=0;function ok(h,s){checked++;if(!h)throw Error(s);}
const n=10,K=types.length,I=[0,1,2,3,4,5],sum=(f)=>I.reduce((a,j)=>a+f(j),0);
const R=I.map(()=>I.map(()=>0n)), M=I.map(()=>I.map(()=>0n)), B=I.map(()=>I.map(()=>0n));
const W=I.map(()=>0n), signed=i=>2*types[i][0]-n, support=i=>types[i][1]!==0;
const integer=Number.isSafeInteger;
function allowedGrouping(d,h,cap) {
 // Each used K_(3,h-3) axis can use one of d retained detour axes.
 // Over the two sides the chosen label sets must be disjoint. Remaining
 // missing directions can share any label. Check one valid assignment.
 if(!h)return cap.reduce((s,v)=>s+v,0)>=10-d;
 const used=Array(d).fill(0),colors=Array(d).fill(0);
 function go(pos){
  if(pos===10-d)return true;
  const color=pos<3?1:pos<h?2:0;
  for(let l=0;l<d;l++)if(used[l]<cap[l]&&(!color||!colors[l]||colors[l]===color)){
   const was=colors[l];if(color)colors[l]=color;used[l]++;
   if(go(pos+1))return true;used[l]--;colors[l]=was;
  }
  return false;
 }
 return go(0);
}
let abNorm=0n,nbb=0n,twobbb=0n,second=0n,stat=0n,demand=0n,twoPath=0n,exteriorSquare=0n;
let cases=0;
for(const p of atoms){
 const {i,r,m,b}=p,[d,b0,h]=types[i],w=BigInt(p.w);W[i]+=w;
 ok(p.w>0&&integer(p.w)&&[r,m,b].every(v=>v.length===K&&v.every(x=>integer(x)&&x>=0)),'nonnegative integer inputs');
 ok(sum(j=>r[j])===d&&sum(j=>m[j])===n-d&&sum(j=>b[j])===b0,'integer root degrees');
 ok(sum(j=>support(j)?0:b[j])===0,'empty diagonal support');
 const ab=sum(j=>(r[j]-m[j])*types[j][1]),bt=sum(j=>b[j]*signed(j));
 ok(ab===bt,'pointwise Ab=Bt');
 ok(sum(j=>(r[j]-m[j])*signed(j))===n+2*b0,'pointwise At=n+2b');
 ok(sum(j=>(r[j]+m[j])*(types[j][1]%2))%2===0,'even odd-incidence neighborhood');
 ok((45+8*d+sum(j=>(r[j]+m[j])*(types[j][0]%2)))%2===b0%2,'face parity at each atom');
 ok(sum(j=>support(j)?m[j]:0)>=h,'used missing directions lead into S');
 const cap=I.flatMap(j=>Array(r[j]).fill(types[j][0]-1));
 ok(allowedGrouping(d,h,cap),'individual detour group capacity and disjoint link colors');
 for(const j of I){
  R[i][j]+=w*BigInt(r[j]);M[i][j]+=w*BigInt(m[j]);B[i][j]+=w*BigInt(b[j]);
 }
 abNorm+=w*BigInt(ab*ab);nbb+=w*BigInt(n*b0*b0);
 twobbb+=w*BigInt(2*b0*sum(j=>b[j]*types[j][1]));
 second+=w*BigInt(signed(i)**2);stat+=w*BigInt(n+2*b0);
 demand+=w*BigInt(2*(n-d));twoPath+=w*BigInt(d*(d-1));
 exteriorSquare+=w*BigInt((r[4]-m[4])**2);cases++;
}
for(const X of [R,M,B])for(const i of I)for(const j of I)ok(X[i][j]===X[j][i],'symmetric endpoint totals');
ok(abNorm===nbb+twobbb,'exact squared signed action on b');
ok(second===stat,'exact all-ones second moment');ok(twoPath>=demand,'enough two-paths');
ok(W[3]>0n&&W[2]>0n,'required high and degree-four types positive');
const S=W[0]+W[1]+W[2]+W[3],L=W[0]+W[1]+W[2];
ok(5n*L>=S&&4n*S<=7n*(W[0]+W[1])+20n*W[2],'both K33 proportions');
ok(755n*(W[0]+W[3])>=243n*S,'degree-two proportion');
const X6Expected=10n*W[4];
ok(exteriorSquare!==X6Expected,'stronger omitted probe excludes this witness');
const receipt={scope:'feasible rational star marginals, not a cube construction',
 types,atoms:cases,totalWeight:String(W.reduce((a,b)=>a+b)),supportWeight:String(S),
 typeWeights:W.map(String),integerAssertions:checked,
 exactEnergy:{left:String(abNorm),right:String(nbb+twobbb)},
 omittedVertexClassProbe:{type:'X6',left:String(exteriorSquare),required:String(X6Expected),
 mismatch:String(exteriorSquare-X6Expected)},kernelChecked:false,unrestrictedRootVerified:false};
process.stdout.write(JSON.stringify(receipt,null,2)+'\n');
