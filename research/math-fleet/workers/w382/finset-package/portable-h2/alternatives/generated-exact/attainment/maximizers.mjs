function physicalMaxima(n) {
 const size=2**n,cap=new Int8Array(size),number=new Uint32Array(size),must=new Uint32Array(size),sample=new Uint32Array(size);
 for(let w=0;w<size;w++){
  let free=true;for(let d=1;3*d<n;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){free=false;break;}
  if(!free){cap[w]=-1;continue;}
  let p=0;for(let x=w;x;x&=x-1)p++;cap[w]=p;number[w]=1;must[w]=sample[w]=w;
 }
 for(let bit=1;bit<size;bit*=2)for(let s=0;s<size;s+=2*bit)for(let j=s+bit;j<s+2*bit;j++){
   const k=j-bit,a=cap[j],b=cap[k];
   if(a<b){cap[j]=b;number[j]=number[k];must[j]=must[k];sample[j]=sample[k];}
   else if(a===b){number[j]+=number[k];must[j]&=must[k];}
 }
 return {cap,number,must,sample};
}
function criticalSites(cap) {
 const critical=new Uint32Array(cap.length);
 for(let w=1;w<cap.length;w++){
   let x=w,out=0;const k=cap[w];
   while(x){const b=x&-x;if(cap[w^b]<k)out|=b;x^=b;}
   critical[w]=out;
 }
 return critical;
}

const v=physicalMaxima(23),ref=criticalSites(v.cap),hist=Array(17).fill(0),
 rank=Array.from({length:15},()=>Array(17).fill(0));let max=0;
for(let w=0;w<v.cap.length;w++){
 if(v.must[w]!==ref[w])throw Error("Invalid optimal intersection at "+w);
 const c=v.number[w];max=Math.max(max,c);hist[Math.min(c,16)]++;rank[v.cap[w]][Math.min(c,16)]++;
}
if(max!==388||hist[1]!==2706754)throw Error("Invalid maximum multiplicity");
console.log(JSON.stringify({width:23,words:v.cap.length,histogram_capped_at_16:hist,
 rank_histograms:rank,maximum_optimum_count:max,unique_optimizers:hist[1],intersection_disagreements:0},null,2));
