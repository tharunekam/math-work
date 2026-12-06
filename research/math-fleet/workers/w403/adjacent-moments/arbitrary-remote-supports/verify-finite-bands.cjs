
function elementary(weights,limit){
 const r=Array(Math.min(limit,weights.length)+1).fill(0n);r[0]=1n;let seen=0;
 for(const w of weights){seen++;for(let j=Math.min(seen,r.length-1);j;j--)r[j]+=w*r[j-1];}return r;
}
function rising(d,n){let x=1n;for(let i=0;i<n;i++)x*=BigInt(d+i);return x;}
function W(d,weights){return elementary(weights,weights.length).reduce((n,x,i)=>n+x*rising(d,i),0n);}
function ceiling(E,r,zeroFixed=false){
 if(!Number.isSafeInteger(E)||E<0||E>300||![1,2,3,4].includes(r))throw Error("expected 0<=E<=300 and 1<=r<=4 for the finite replay");
 const L=[0,4,6,9,36][r],low=Array.from({length:zeroFixed?0:E},(_,i)=>1n<<BigInt(i+1)),off=Array.from({length:E+1},(_,i)=>1n<<BigInt(i)),all=[];
 for(let k=0;k<r;k++)all.push(...off);
 const bound=elementary(all,L).reduce((z,x,j)=>z+x*rising(3,j)*W(3+j,low),0n);
 return {E,r,L,zeroFixed,bound:bound.toString(),minimumH:bound.toString(2).length};
}
function polynomial(d,marks,D){
 const rows=[Array(D+1).fill(0n)];rows[0][0]=1n;
 for(const [v,e] of marks){
  rows.push(Array(D+1).fill(0n));for(let j=rows.length-1;j>0;j--)for(let g=v;g<=D;g++)rows[j][g]+=rows[j-1][g-v]<<BigInt(e);
 }
 return rows.reduce((out,x,j)=>out.map((s,i)=>s+rising(d,j)*x[i]),Array(D+1).fill(0n));
}
function audit(){
 const table=[];for(const E of [0,1,2,4,8,16,32])for(let r=1;r<=4;r++)for(const empty of [false,true])table.push(ceiling(E,r,empty));
 let seed=26903;function rand(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%k;}
 let gradeComparisons=0,congruences=0;
 for(let n=0;n<280;n++){
  const r=1+rand(4),E=rand(6),u=1+rand(3),{L,bound,minimumH:H}=ceiling(E,r),D=L*u,mask=(1n<<BigInt((D+1)*H))-1n;
  const v=[u];while(v.length<r){const a=u+1+rand(D-u);if(!v.includes(a))v.push(a);}
  const marks=[];for(let e=1;e<=E;e++)if(rand(2))marks.push([0,e]);
  for(const j of v)for(let e=0;e<=E;e++)if(rand(2))marks.push([j,e]);
  const high=[(D+1)*H+rand(31),(D+1)*H+31+rand(31)];
  for(const d of [1,3]){
   const rows=polynomial(d,marks,D);
   for(const x of rows){if(x>BigInt(bound)||x>>BigInt(H))throw Error("coefficient ceiling");gradeComparisons++;}
   const evalRows=rows.reduceRight((z,x)=>(z<<BigInt(H))+x,0n);
   const direct=W(d,[...marks.map(([i,e])=>1n<<BigInt(i*H+e)),...high.map(e=>1n<<BigInt(e))]);
   if((direct&mask)!==evalRows)throw Error("truncated equality lifting");congruences++;
  }
 }
 return {examples:table,gradeComparisons,congruences};
}
if(typeof module!=='undefined')module.exports={ceiling,audit};
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(audit(),null,2));
