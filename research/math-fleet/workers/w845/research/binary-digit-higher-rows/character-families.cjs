'use strict';
// R stores the coefficients of all rows except weight one. G is the product of the known bit factors.
function solveFamily(free,H,limit=Infinity,anchor=[]){
 const A=new Int8Array(H+1),rows=free.map(()=>new Int8Array(H+1)),co=new Int32Array(H+1),R=new Int32Array(H+1),G=new Int32Array(H+1),counts=Array(H+1).fill(0),sign=Array.from({length:10},()=>new Int8Array(10));
 if(free.length>8||free.length<1||new Set(free).size!==free.length||free.some(k=>k<2||k>9))throw Error('one or two free higher weights');
 let raw=Array(H+1).fill(0);raw[0]=1;for(let k=1;k<=9;k++)for(let n=k;n<=H;n++)raw[n]+=raw[n-k];if(Math.max(...raw)>2**30)throw Error('out of range');
 A[0]=co[0]=R[0]=G[0]=1;for(const r of rows)r[0]=1;counts[0]=1;let max=0,witness=[],visits=0;
 const partial=Array.from({length:free.length+1},()=>new Int32Array(H+1));for(const g of partial)g[0]=1;
 const bits=Array.from({length:H+1},()=>[]);
 for(let k=2;k<=9;k++)if(!free.includes(k))for(let n=k,r=0;n<=H;n*=2,r++)bits[n].push([k,r]);
 const jobs=Array.from({length:H+1},(_,n)=>free.map((k,i)=>n%k===0?i:-1).filter(i=>i>=0));
 const digestRows=n=>Array.from({length:9},(_,i)=>{let k=i+1;return Array.from({length:Math.floor(n/k)},(_,j)=>{let t=j+1;let v;if(k===1)v=A[t];else if(free.includes(k))v=rows[free.indexOf(k)][t];else{v=1;for(let r=0;t;r++,t>>=1)if(t&1)v*=sign[k][r]}return v===1?'+':'-'}).join('')});
 // Insert a binomial in descending order; divide it out in ascending order.
 function shift(n,x,ins){if(ins)for(let i=H;i>=n;i--)G[i]+=x*G[i-n];else for(let i=n;i<=H;i++)G[i]-=x*G[i-n]}
 function visit(n,weight){
   if(n>H||visits>=limit)return;visits++;let q=0;
   for(let i=1;i<n;i++)q+=A[i]*R[n-i];
   // Prefix convolutions of unrestricted higher rows, before the new raw signs enter.
   const bases=[0];for(let h=0;h<free.length;h++){let z=bases[h];for(let i=1;i*free[h]<n;i++)z+=rows[h][i]*partial[h][n-i*free[h]];bases.push(z)}
   // A group of identical exponents is determined by its number of negative signs.
   const b=bits[n];let choose=1;
   for(let negative=0;negative<=b.length;negative++){
     for(let i=0;i<b.length;i++){const [k,r]=b[i],s=i<negative?-1:1;sign[k][r]=s;shift(n,s,true)}
     let c=G[n];for(let j=1;j<n;j++)c+=co[j]*G[n-j];const options=jobs[n];
     for(let mask=0;mask<2**options.length;mask++){
       for(let z=0;z<options.length;z++){const i=options[z],s=mask&(1<<z)?-1:1;rows[i][n/free[i]]=s} let add=0;for(let h=0;h<free.length;h++){if(n%free[h]===0)add+=rows[h][n/free[h]];partial[h+1][n]=bases[h+1]+add}const t=partial[free.length][n];
       co[n]=t;R[n]=c+t;
       // Parity prescribes the candidate output and determines the first-row sign.
       for(const out of raw[n]%2?[-1,1]:[0]){
         const s=out-q-R[n];if(Math.abs(s)!==1||(anchor.length>=n&&anchor[n-1]!==s))continue;
         A[n]=s;counts[n]+=weight*choose;if(!Number.isSafeInteger(counts[n]))throw Error('exact count overflow');
         if(n>max){max=n;witness=digestRows(n)}
         visit(n+1,weight*choose);
       }
       if(visits>=limit)break;
     }
     for(let i=b.length-1;i>=0;i--)shift(n,i<negative?-1:1,false);
     choose=choose*(b.length-negative)/(negative+1);
     if(visits>=limit)break;
   }
 }
 visit(1,1);return {free,horizon:H,visits,exhausted:visits<limit,maximum:max,witness,counts:counts.slice(0,max+2)};
}

function verifyRows(result){const H=result.maximum,free=new Set([1,...result.free]);let P=Array(H+1).fill(0n);P[0]=1n;
 for(let k=1;k<=9;k++){const w=[1n,...Array.from(result.witness[k-1],s=>s==='+'?1n:s==='-'?-1n:(()=>{throw Error('invalid sign')})())];if(w.length!==1+Math.floor(H/k))throw Error('length');for(let j=1;j<w.length;j++)if(!free.has(k)){let s=1n;for(let i=1;i<=j;i*=2)if(i&j)s*=w[i];if(s!==w[j])throw Error('failed character')}let Q=Array(H+1).fill(0n);for(let i=0;i<=H;i++)for(let j=0;j<w.length&&i+k*j<=H;j++)Q[i+k*j]+=P[i]*w[j];P=Q}
 if(P.some(y=>y>1n||y< -1n))throw Error('nonflat witness');return P.map(Number)}
module.exports={solveFamily,verifyRows};
if(require.main===module){const H=Number(process.argv[2]),free=process.argv.slice(3).map(Number);if(!Number.isInteger(H)||H<1)throw Error('expected horizon followed by free higher weights');const v=solveFamily(free,H);verifyRows(v);console.log(JSON.stringify(v,null,2))}
