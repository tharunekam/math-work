function automaton(m,cap=2e5) {
 const bits=1<<m,all=(1n<<BigInt(bits))-1n,mask=bits-1;
 const tables=Array.from({length:3},()=>Array(bits).fill(0n));
 for(let l=0;l<3;l++)for(let s=0;s<bits;s++){
   const b=Number(l===2);if(!b&&(s&1)!==l)continue;
   for(let o=0;o<=1;o++){
       let sp=((b+2*s) ^ (s|((s>>>1)+(o<<(m-1)))))&mask;
       tables[l][s]|=1n<<BigInt(sp);
   }
 }
 const powers=Array.from({length:bits},(_,i)=>1n<<BigInt(i));
 const states=[all],ids=new Map([[all,0]]),rows=[];
 for(let i=0;i<states.length;i++){let U=states[i],r=[];for(let l=0;l<3;l++){let V=0n;for(let s=0;s<bits;s++)if(U & powers[s])V|=tables[l][s];if(!V){r.push(-1);continue;}if(!ids.has(V)){if(states.length>=cap)return{capped:true,size:ids.size};ids.set(V,states.length);states.push(V);}r.push(ids.get(V));}rows.push(r);}
 return {capped:false,size:states.length,rows};
}
function bound(m,cap,n) {let d=automaton(m,cap);if(d.capped)return d;let v=d.rows.map(()=>1n);
 for(let i=0;i<n;i++)v=d.rows.map(r=>r.reduce((s,j)=>s+(j<0?0n:v[j]),0n));
 let w=d.rows.map(r=>r.reduce((s,j)=>s+(j<0?0n:v[j]),0n));let h=0;for(let i=1;i<v.length;i++)if(w[i]*v[h]>w[h]*v[i])h=i;
 return {m,size:d.size,N:n,numerator:w[h].toString(),denominator:v[h].toString(),decimal:Number(w[h])/Number(v[h]),finiteWords:v[0].toString(),index:h};
}
for (let m=1;m<=7;m++){
  let r=bound(m,70000,80);
  if(r.capped)throw Error('state enumeration incomplete');
  if(BigInt(r.numerator)*1000n>=BigInt(r.denominator)*2256n && m===7)throw Error('claimed rational bound failed');
  console.log(JSON.stringify(r));
}
