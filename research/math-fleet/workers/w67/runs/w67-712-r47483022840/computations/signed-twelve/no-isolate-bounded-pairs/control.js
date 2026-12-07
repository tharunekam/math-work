function checkPairIdentities(){
 let seed=712, cases=0, triples=0;const rnd=k=>((seed=(Math.imul(1664525,seed)+1013904223)>>>0)%k);
 for(let sample=0;sample<60;sample++){
   const n=12,out=Array(n).fill(0),inc=Array(n).fill(0);
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){const c=rnd(4);if(c<2){const a=c?i:j,b=c?j:i;out[a]|=1<<b;inc[b]|=1<<a;}}
   const pc=x=>{let c=0;while(x){x&=x-1;c++;}return c;},degrees=out.map(pc);
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){
     let f=0,h=0,p=0;
     for(let k=0;k<n;k++)if(k!==i&&k!==j){
       const pt=[i,j,k];if(pt.some(u=>pt.every(v=>u===v||!!(out[u]&(1<<v)))))f++;else if(rnd(5)===0)h++;else p++;triples++;
     }
     const predicted=pc(inc[i]&inc[j])+Number(!!(out[i]&(1<<j)))*(degrees[i]-1)+Number(!!(out[j]&(1<<i)))*(degrees[j]-1);
     if(predicted!==f||6-(p-h)!==predicted-4+2*h)throw Error("Pair identity control failed");
     cases++;
   }
 }
 return {cases,triples};
}
module.exports={checkPairIdentities};
