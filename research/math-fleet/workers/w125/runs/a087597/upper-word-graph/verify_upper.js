// Run with Node.js. All arithmetic in the finite checks is exact.
function verifyUpper(){
 const mod=(x,m)=>((x%m)+m)%m;
 const distance=(a,b)=>Math.abs(a-b);
 const edges=Array.from({length:10},()=>[]);
 for(let b=0;b<10;b++)for(let a=0;a<10;a++){
   // For a multidigit head, compare the next block digit a with the next head digit c.
   const reflection=2*b-a, force=reflection===a||reflection<0||reflection>9;
   for(let c=0;c<10;c++){
     const two=(a-c)%5===0 && (distance(b,a)-distance(b,c))%2===0;
     const five=(a-c)%2===0 && (distance(b,a)-distance(b,c))%5===0;
     if(two&&a!==c)throw Error("class-two ambiguity");
     if(five&&a!==c&&c!==reflection)throw Error("wrong reflection");
     if(force&&(two||five)&&a!==c)throw Error("nonrigid edge");
   }
   // A positive one-digit head has b>0. Its canonical difference is exactly zero.
   const classTwoEnd=a%5===0&&distance(a,b)%2===0;
   const classFiveEnd=a%2===0&&distance(a,b)%5===0;
   if(force&&(b===0||(!classTwoEnd&&!classFiveEnd)))edges[b].push(a);
 }
 for(const b of [0,9])for(const a of [0,9])if(!edges[b].includes(a))throw Error("missing extreme edge");
 // Independently exercise the rotation identities by constructing decimal integers.
 function read(ds){return ds.reduceRight((n,d)=>10*n+d,0)}
 function closed(ds){return ds.map((d,i)=>distance(d,ds[(i+1)%ds.length]))}
 function difference(n){const s=String(n);let v=0;for(let j=1;j<s.length;j++)v=10*v+Math.abs(Number(s[j])-Number(s[j-1]));return v}
 let tested=0;
 for(let w=1;w<=4;w++)for(let code=0;code<10**w;code++){
   const ds=Array.from({length:w}, (_,j)=>Math.floor(code/10**j)%10), next=ds.slice(1).concat(ds[0]);
   const b=ds[0],a=next[0],v=read(ds),e=read(closed(ds)),d=10**w-1;
   if(d*b+v!==10*read(next)||d*distance(a,b)+e!==10*read(closed(next)))throw Error("rotation mismatch");
   for(let top=1;top<10;top++){
     const head=100*top+10*a+b, h=Math.floor(head/10);
     if(d*head+v!==10*(d*h+read(next)))throw Error("input normalization");
     if(d*difference(head)+e!==10*(d*difference(h)+read(closed(next))))throw Error("output normalization");
   }
   tested++;
 }
 let matrix=Array.from({length:10},(_,i)=>edges.map((_,j)=>BigInt(i===j)));
 const words=[];
 for(let w=1;w<=24;w++){
   matrix=matrix.map(row=>edges.map((_,j)=>edges.reduce((acc,out,i)=>acc+(out.includes(j)?row[i]:0n),0n)));
   const n=matrix.reduce((acc,row,i)=>acc+row[i],0n);
   if(w<=5){
     let explicit=0n;
     for(let m=0;m<10**w;m++){
       const ds=Array.from({length:w},(_,i)=>Math.floor(m/10**i)%10);
       if(ds.every((a,i)=>edges[a].includes(ds[(i+1)%w])))explicit++;
     }
     if(explicit!==n)throw Error("closed-walk count disagreement");
   }
   words.push(String(n));
 }
 return {edges,pointedWordsByWidth:words,rotationWordsTested:tested,multidigitHeadsChecked:9*tested};
}
console.log(JSON.stringify(verifyUpper(),null,2));
