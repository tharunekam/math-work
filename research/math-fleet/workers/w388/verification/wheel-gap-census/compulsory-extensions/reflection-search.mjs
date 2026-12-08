function searchCompulsory(rank,width,forced,omit,phaseCap=Infinity,nodeLimit=5e6) {
 const period=forced.reduce((a,b)=>a*b,1), slots=rank-1-forced.length;
 const primes=[];
 for(let p=3;p<width;p+=2){
   if(p===omit||forced.includes(p))continue;
   let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break}
   if(ok)primes.push(p);
 }
 const residues=primes.map(p=>Uint16Array.from({length:width+1},(_,i)=>i%p));
 const hist=primes.map(p=>new Uint16Array(p)); const gcd=(a,b)=>b?gcd(b,a%b):a;
 const phaseResults=[];let total=0;
 function search(s,i,b,record){
   if(++total>nodeLimit)throw Error('node-limit');
   if(s.length<=b)return {classes:record,private:s};
   if(!b||i===primes.length)return;
   const bins=new Uint16Array(width+1); let first;
   for(let j=i;j<primes.length;j++){
      const row=hist[j];row.fill(0);const res=residues[j];let top=0;
      for(const n of s){const x=++row[res[n]];if(x>top)top=x;}
      if(j===i)first=Uint16Array.from(row);else if(top>1)bins[top]++;
   }
   let remain=b-1,cap=b-1,next=1;
   for(let k=Math.ceil(width/primes[i])+1;k>=2;k--){
     const use=Math.min(bins[k],remain);cap+=use*(k-1);remain-=use;
     if(bins[k]>use){next=k;break}
   }
   let maxFirst=0;for(const x of first)if(x>maxFirst)maxFirst=x;
   if(cap+Math.max(next,maxFirst)<s.length)return;
   if(cap+next>=s.length){const v=search(s,i+1,b,record);if(v)return v;}
   const p=primes[i];const res=residues[i];
   for(let r=0;r<p;r++)if(first[r]>=2&&cap+first[r]>=s.length){
      const found=search(s.filter(n=>res[n]!==r),i+1,b-1,[...record,[p,r]]);if(found)return found;
   }
 }
 for(let a=0;a<Math.min(period,phaseCap);a++){
   const mirror=(period-(a+width+1)%period)%period;if(mirror<a)continue;
   const s=Array.from({length:width},(_,i)=>i+1).filter(x=>gcd(x+a,period)===1);
   const prev=total;let found=search(s,0,slots,[]);phaseResults.push([a,mirror,total-prev]);
   if(found)return {found:{phase:a,firstRows:forced.map(p=>[p,(p-a%p)%p]),...found},total,phaseResults};
 }
 return {found:null,total,phaseResults};
}
const [rank,width,omitted,...forced]=process.argv.slice(2).map(Number);
if (![rank,width,omitted,...forced].every(n=>Number.isInteger(n)&&n>=2)) throw Error("provide rank, half-width, omitted prime and forced odd primes");
console.log(JSON.stringify(searchCompulsory(rank,width,forced,omitted,Infinity,Infinity)));
