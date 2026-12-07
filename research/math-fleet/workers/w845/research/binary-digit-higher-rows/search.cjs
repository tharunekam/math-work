'use strict';
function searchDigital(horizon,free=0){
 if(!Number.isInteger(horizon)||horizon<1||!Number.isInteger(free)||free<0||free>9||free===1)throw Error('bad scope');
 const a=Array.from({length:10},()=>new Int8Array(horizon+1)),g=Array.from({length:10},()=>new Int32Array(horizon+1));
 for(let k=1;k<=9;k++)a[k][0]=g[k][0]=1;
 const bound=Array(horizon+1).fill(0);bound[0]=1;
 for(let k=1;k<=9;k++)for(let n=k;n<=horizon;n++)bound[n]+=bound[n-k];
 if(Math.max(...bound)>2**30)throw Error('unsafe integer bound');
 const choices=Array.from({length:horizon+1},(_,n)=>[2,3,4,5,6,7,8,9].filter(k=>n%k===0));
 const counts=Array(horizon+1).fill(0);counts[0]=1;let maximum=0,best=[],states=0;
 function step(n){
   if(n>horizon)return;states++;const base=new Int32Array(10);
   for(let k=2;k<=9;k++){let z=base[k-1];for(let j=1;j*k<n;j++)z+=a[k][j]*g[k-1][n-j*k];base[k]=z}
   let fixed=base[9];for(let j=1;j<n;j++)fixed+=a[1][j]*g[9][n-j];
   const ws=choices[n];
   function choose(pos,add){
     if(Math.abs(fixed+add)>ws.length-pos+2)return;
     if(pos<ws.length){
       const k=ws[pos],j=n/k,bit=j&-j;
       if(k!==free&&j!==bit){let s=a[k][j-bit]*a[k][bit];a[k][j]=s;choose(pos+1,add+s)}
       else for(const s of [-1,1]){a[k][j]=s;choose(pos+1,add+s)}
       return;
     }
     let v=0;for(let k=2;k<=9;k++){if(n%k===0)v+=a[k][n/k];g[k][n]=base[k]+v}
     for(const s of [-1,1]){
       if(Math.abs(fixed+add+s)>1)continue;
       a[1][n]=s;if(!Number.isSafeInteger(++counts[n]))throw Error('unsafe count');
       if(n>maximum){maximum=n;best=Array.from({length:9},(_,k)=>Array.from(a[k+1].slice(1,Math.floor(n/(k+1))+1),x=>x===1?'+':'-').join(''))}
       step(n+1);
     }
   }
   choose(0,0);
 }
 step(1);return {horizon,unrestricted:free?[1,free]:[1],maximum,states,counts:counts.slice(0,maximum+2),best};
}
module.exports={searchDigital};
if(require.main===module)console.log(JSON.stringify(searchDigital(Number(process.argv[2]||120),Number(process.argv[3]||0)),null,2));
