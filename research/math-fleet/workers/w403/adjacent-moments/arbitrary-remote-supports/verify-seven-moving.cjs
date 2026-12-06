'use strict';
const assert = require('node:assert/strict');

function highMod9(jmin=8) {
 function mod(x){return ((x%3)+3)%3}
 function feasible(rows) {
   let pivot=0;
   for(let c=0;c<8;c++){
     const ix=rows.findIndex((r,i)=>i>=pivot&&r[c]);
     if(ix<0)continue;
     [rows[pivot],rows[ix]]=[rows[ix],rows[pivot]];
     const a=rows[pivot][c];rows[pivot]=rows[pivot].map(v=>v*a%3);
     for(let i=0;i<rows.length;i++)if(i!==pivot&&rows[i][c]){
       const b=rows[i][c];rows[i]=rows[i].map((v,h)=>mod(v-b*rows[pivot][h]));
     }pivot++;
   }
   return !rows.some(r=>r.slice(0,8).every(x=>x===0)&&r[8]);
 }
 let maxJ=0,best=[],byJ={},feasibleSpectra=0;
 function test(v) {
   const L=v.reduce((a,b)=>a+b);if(L<jmin||v.filter(x=>x===v[0]).length%3)return;
   let mask=1n;for(const a of v)mask|=mask<<BigInt(a);
   if(mask!==(1n<<BigInt(L+1))-1n)return;
   const signs=Array(7).fill(1);
   let max=0;
   for(let pattern=0;pattern<128;pattern++){
     for(let i=0;i<7;i++)signs[i]=(pattern&(1<<i))?-1:1;
     if(mod(signs.reduce((a,s,i)=>a+(v[i]===v[0]?s:0),0)))continue;
     const pairs=Array(L+1).fill(0);
     const row=Array.from({length:L+1},()=>Array(9).fill(0));
     for(let i=0;i<7;i++){
       row[v[i]][7]+=signs[i];
       for(let h=0;h<i;h++){
         const d=v[i]+v[h],a=signs[i]*signs[h];
         pairs[d]+=a;row[d][i]+=2*a;row[d][h]+=2*a;
         for(let k=0;k<h;k++)row[d+v[k]][8]+=2*a*signs[k];
       }
     }
     if(pairs.some(x=>mod(x)))continue;
     for(let q=0;q<=L;q++)row[q][8]+=2*pairs[q]/3;
     for(let j=L;j>=jmin;j--){
       if(j<=max)break;
       if(feasible(row.slice(L-j+4).map(r=>r.map(mod)))){max=j;break;}
     }
   }
   if(!max)return;feasibleSpectra++;byJ[max]=(byJ[max]||0)+1;
   if(max>maxJ){maxJ=max;best=[];}if(max===maxJ)best.push(v);
 }
 function parts(r,left,min,v){if(!r){test(v);return}for(let a=min;a*r<=left;a++)parts(r-1,left-a,a,[...v,a]);}
 parts(7,43,1,[]);return{maxJ,best,byJ,feasibleSpectra};
}

function checkModNineIndependently() {
  const residue=(x,p)=>(x%p+p)%p;
  let testedProfiles=0, viablePhases=0, consistencyChecks=0;
  const surviving=new Set();
  function coefficients(v,epsilon,options) {
    const L=v.reduce((x,y)=>x+y);
    const e=Array.from({length:6},()=>Array(L+1).fill(0));
    e[0][0]=1;
    for(let i=0;i<7;i++){
      const unit=residue(epsilon[i]*(1+3*options[i]),9),shift=v[i];
      for(let k=Math.min(5,i+1);k>=1;k--)for(let d=L;d>=shift;d--)
        e[k][d]=residue(e[k][d]+unit*e[k-1][d-shift],9);
    }
    const out=[];
    for(let d=L-23+4;d<=L;d++){
      const r=residue(3*options[7]*e[1][d]+2*e[2][d]+6*e[3][d]+3*e[5][d],9);
      if(r%3)return null;
      out.push(r/3);
    }
    return out;
  }
  function half(columns,initial) {
    let frontier=[initial];
    for(const c of columns)frontier=frontier.flatMap(v=>[0,1,2].map(t=>v.map((x,j)=>residue(x+t*c[j],3))));
    return frontier;
  }
  function examine(v) {
    const L=v.reduce((x,y)=>x+y);
    if(L<23||v[0]!==1||v.filter(x=>x===1).length%3)return;
    let attainable=[0];
    for(const z of v)attainable=[...new Set([...attainable,...attainable.map(d=>d+z)])];
    if(attainable.length!==L+1)return;
    testedProfiles++;
    for(let mask=0;mask<128;mask++){
      const epsilon=v.map((_,i)=>(mask&(1<<i))?-1:1),e2=Array(L+1).fill(0);
      for(let i=0;i<7;i++)for(let j=0;j<i;j++)e2[v[i]+v[j]]+=epsilon[i]*epsilon[j];
      if(e2.some(x=>residue(x,3)))continue;
      if(residue(epsilon.reduce((z,s,i)=>z+(v[i]===1?s:0),0),3))continue;
      viablePhases++;
      const zeros=Array(8).fill(0),baseline=coefficients(v,epsilon,zeros);
      if(baseline===null)throw Error('early modulus');
      const columns=zeros.map((_,h)=>{
        const opts=zeros.slice();opts[h]=1;
        return coefficients(v,epsilon,opts).map((x,i)=>residue(x-baseline[i],3));
      });
      const test=Array.from({length:8},(_,i)=>(i+mask)%3);
      const simultaneous=coefficients(v,epsilon,test);
      if(!simultaneous.every((x,i)=>x===residue(baseline[i]+columns.reduce((s,c,h)=>s+test[h]*c[i],0),3)))throw Error('nonlinear affine lifting');
      consistencyChecks++;
      const left=new Set(half(columns.slice(0,4),baseline).map(row=>row.join('')));
      const right=half(columns.slice(4),baseline.map(()=>0));
      if(right.some(row=>left.has(row.map(x=>residue(-x,3)).join(''))))surviving.add(v.join(','));
    }
  }
  for(let total=23;total<=43;total++){
    function partitions(left,n,lo,list) {
      if(n===1){if(left>=lo)examine([...list,left]);return;}
      for(let e=lo;e*n<=left;e++)partitions(left-e,n-1,e,[...list,e]);
    }
    partitions(total,7,1,[]);
  }
  return {testedProfiles,viablePhases,consistencyChecks,surviving:[...surviving]};
}

function verify() {
  const primary=highMod9(23),independent=checkModNineIndependently();
  assert.equal(primary.maxJ,23);
  assert.deepEqual(primary.best,[[1,1,1,4,4,4,8]]);
  assert.deepEqual(independent.surviving,['1,1,1,4,4,4,8']);
  const result={maximumNormalizedDegree:43,primary,independent};
  assert.deepEqual(result,require('./seven-moving-check.json'));
  return result;
}
module.exports={highMod9,checkModNineIndependently,verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
