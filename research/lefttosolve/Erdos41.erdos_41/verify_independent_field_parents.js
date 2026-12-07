"use strict";
function test(p){
 const mod=x=>(x%p+p)%p, q=p**3;
 const enc=v=>v[0]+p*v[1]+p*p*v[2];
 const dec=Array.from({length:q},(_,i)=>[i%p,Math.floor(i/p)%p,Math.floor(i/(p*p))]);
 const plus=(a,b)=>enc(dec[a].map((x,i)=>mod(x+dec[b][i])));
 const diff=(a,b)=>enc(dec[a].map((x,i)=>mod(x-dec[b][i])));
 const mul=(a,k)=>enc(dec[a].map(x=>mod(x*k)));
 const curve=Array.from({length:p},(_,i)=>enc([i,i*i%p,i*i*i%p]));
 const D=[];
 for(const a of curve)for(const b of curve)if(a!==b)D.push(diff(a,b));
 if(new Set(D).size!==D.length)throw Error("curve is not Sidon");
 const P=[];for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)P.push({i,j,s:plus(curve[i],curve[j])});
 const w=new Uint16Array(q);
 for(const a of P)for(const b of P)if(a.i!==b.i&&a.i!==b.j&&a.j!==b.i&&a.j!==b.j)w[diff(a.s,b.s)]++;
 const sw=w.reduce((a,b)=>a+b), sq=w.reduce((a,b)=>a+b*b,0);
 if(w[0]||sw!==P.length*(p-2)*(p-3)/2||Math.max(...w)>p/2)throw Error("primitive count");
 const H=Array.from({length:p},()=>0);
 for(let k=1;k<p;k++)for(let z=1;z<q;z++)H[k]+=w[z]*w[mul(z,k)];
 const nonCollinearTotal=sw*sw-H.reduce((a,b)=>a+b,0);
 const [g,n1,n2]=[(q-1)*(q-p)*(q-p*p), q-1,(q-1)*(q-p)];
 let first=0n,second=0n;
 for(const d of D){
   first+=BigInt(sw)*BigInt(g/n1);
   for(const e of D){
     let kk=0;for(let k=1;k<p;k++)if(mul(d,k)===e){kk=k;break;}
     second+=kk?BigInt(H[kk])*BigInt(g/n1):BigInt(nonCollinearTotal)*BigInt(g/n2);
   }
 }
 let direct={};
 if(p===5){
   // Every ordered independent basis of F5^3, by column images.
   const scale=Array.from({length:q},(_,x)=>Array.from({length:p},(_,k)=>mul(x,k)));
   const sums=Array.from({length:q},(_,x)=>Array.from({length:q},(_,y)=>plus(x,y)));
   let num=0,sum1=0,sum2=0,min=Infinity,max=0;
   for(let a=1;a<q;a++)for(let b=1;b<q;b++){
     if(scale[a].includes(b))continue;
     const plane=new Uint8Array(q);
     for(let i=0;i<p;i++)for(let j=0;j<p;j++)plane[sums[scale[a][i]][scale[b][j]]]=1;
     const heads=D.map(d=>sums[scale[a][dec[d][0]]][scale[b][dec[d][1]]]);
     for(let c=1;c<q;c++)if(!plane[c]){
       let X=0;
       for(let h=0;h<D.length;h++)X+=w[sums[heads[h]][scale[c][dec[D[h]][2]]]];
       num++;sum1+=X;sum2+=X*X;min=Math.min(min,X);max=Math.max(max,X);
     }
   }
   if(num!==g||BigInt(sum1)!==first||BigInt(sum2)!==second)throw Error("complete GL moment");
   direct={enumerated:num,minimum:min,maximum:max};
 }
 return {field:p,directed_gaps:D.length,four_site_records:sw,max_discrepancy_load:Math.max(...w),gl_size:g,sum_X:String(first),sum_X_squared:String(second),...direct};
}
function lift(){
 let min=Infinity;
 for(let target=-4;target<=4;target++){
   let n=0;for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)n+=Number(a+b-c-d===target);
   if(!n)throw Error("missing correction");min=Math.min(min,n);
 }
 return {all_corrections_checked:9,per_coordinate_minimum_numerator:min,denominator:81};
}
console.log(JSON.stringify({fields:[5,7,11,13].map(test),integer_lifts:lift()},null,2));
