'use strict';
function factorial(n){let r=1n;for(let i=2;i<=n;i++)r*=BigInt(i);return r;}
function odd(x){while(!(x&1n))x>>=1n;return x;}
function val(x){let t=0;while(!(x&1n)){x>>=1n;t++;}return t;}
function moment(d,marks){let z=Array(marks.length+1).fill(1n);
 for(const w of marks)z=z.slice(0,-1).map((x,i)=>x+BigInt(d+i)*w*z[i+1]);return z[0];}
function full(d,marks){
 const terms=new Map();
 for(let mask=0;mask<2**marks.length;mask++){let z=1n,g=0,n=0;
  for(let i=0;i<marks.length;i++)if(mask&(1<<i)){z*=BigInt(d+n++)*marks[i].w;g+=marks[i].v;}
  terms.set(g,(terms.get(g)||0n)+z);
 }return terms;
}
function run(){
 let state=691087,extremeChecks=0,checks=0,rankThreeSurvivors=0;
 function draw(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;}
 for(let i=0;i<1024;i++){const n=4+draw(6),m=Array.from({length:n},(_,u)=>({w:1n<<BigInt(1+2*u+draw(2)),v:draw(7)-3}));
 for(const d of [1,3]){
  const a=full(d,m);
  for(const sign of [1,-1]){const active=m.filter(z=>sign*z.v>0),frozen=m.filter(z=>z.v===0).map(z=>z.w);
   const target=Math.max(...Array.from(a.keys(),e=>sign*e))*sign;
   if(target!==active.reduce((x,z)=>x+z.v,0))throw Error('extremal degree');
   const expected=active.reduce((x,z,i)=>x*z.w*BigInt(d+i),1n)*moment(d+active.length,frozen);
   if(a.get(target)!==expected)throw Error('mixed endpoint');extremeChecks++;
  }
 }}
 // On two nested nonzero proper faces, both incidence count pairs must be
 // odd/odd. Their difference must be a possible isolated nonempty group.
 for(let xo=0;xo<2;xo++)for(let xe=0;xe<2;xe++)for(let yo=0;yo<2;yo++)for(let ye=0;ye<2;ye++){
  checks++;
  const innerFace=xo===1&&xe===1,outerFace=(xo+yo)%2===1&&(xe+ye)%2===1;
  const isolatedAllowed=(yo===1||ye===1);
  if(innerFace&&outerFace&&isolatedAllowed)rankThreeSurvivors++;
 }
 if(rankThreeSurvivors)throw Error('nested-face parity');
 // Verify the first nonconstant coefficient used in the transverse equation.
 let transverseChecks=0, reciprocalChecks=0;
 for(let i=0;i<128;i++){
  const marks=Array.from({length:5},(_,u)=>({w:1n<<BigInt(1+2*u+draw(2)),v:u<2?0:1+draw(3)}));
  const C=marks.filter(m=>m.v===0).map(m=>m.w),p=Math.min(...marks.filter(m=>m.v>0).map(m=>m.v));
  const S=marks.filter(m=>m.v===p).reduce((a,m)=>a+m.w,0n);
  for(let d=1;d<=16;d++){const a=full(d,marks),o=odd(factorial(d-1));
   if(o*a.get(p)!==o*BigInt(d)*moment(d+1,C)*S || val(o*a.get(p))!==val(BigInt(d))+val(S))throw Error('first transverse degree');transverseChecks++;
    const moving=marks.filter(m=>m.v>0),degree=moving.reduce((sum,m)=>sum+m.v,0);
    const minimal=moving.filter(m=>m.v===p),maxWeight=minimal.reduce((z,m)=>m.w>z?m.w:z,1n);
    const numerator=minimal.reduce((z,m)=>z+maxWeight/m.w,0n),D=d+moving.length-1;
    if(a.get(degree-p)*BigInt(D)*moment(D+1,C)*maxWeight!==a.get(degree)*moment(D,C)*numerator)throw Error('reciprocal coefficient');
    if(val(a.get(degree-p))-val(a.get(degree))!==-val(BigInt(D))-val(maxWeight))throw Error('reciprocal valuation');reciprocalChecks++;
  }
 }
 let parityRows=0,rankTwoSurvivors=0;
 for(let K=3;K<=40;K++)for(let J=3;J<=40;J++)for(let a=1;a<K;a++)for(let b=1;b<J;b++){
   if((K-a)%2!==1 || (J-b)%2!==1) continue;
   parityRows++;
   if(K%2===0 && J%2===0)continue;
   if(a%2===0 && b%2===0)continue;
   if(val(BigInt(K))-val(BigInt(J+2))===val(BigInt(a))-val(BigInt(b+2)))rankTwoSurvivors++;
 }
 if(rankTwoSurvivors)throw Error('facet parity');
 return {extremeChecks,transverseChecks,reciprocalChecks,completeNestedParityAssignments:checks,rankThreeSurvivors,boundedRankTwoParityRows:parityRows,rankTwoSurvivors};
}
console.log(JSON.stringify(run(),null,2));