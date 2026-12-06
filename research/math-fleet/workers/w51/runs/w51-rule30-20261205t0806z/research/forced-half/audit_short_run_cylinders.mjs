import assert from 'node:assert/strict';

const tick=(n,b)=>(n>>1n)^(n|(n*2n+BigInt(b)));
function released(d,q){
  const base=BigInt(((d%2===0?5:1)*2**d-2)/3);
  let n=(BigInt(q)<<BigInt(d+1))+base;
  for(let t=0;t<=d;t++)n=tick(n,1);
  return n;
}
function word(n,K,drive){
  let x=0;
  for(let t=0;t<K;t++){x+=Number(n&1n)*2**t;n=tick(n,drive(t));}
  return x;
}
const drives=[()=>0,()=>1,t=>Number(t%7===2||t%7===6),t=>Number(t>=5),t=>(0x9b8d>>t)&1];
let permutations=0,outputWords=0,translated=0,profileClasses=0,whiteClasses=0,completeSpectra=0;
for(const d of [0,1,2,3,4,5,6,7,8,9,12]){
  for(let K=1;K<=10;K++){
    const mod=2**K,seen=drives.map(()=>Array(mod).fill(-1));
    for(let q=0;q<mod;q++){
      const original=released(d,q),later=released(d,q+3*mod);
      for(const [di,drive] of drives.entries()){
        const trace=word(original,K,drive);
        assert.equal(seen[di][trace],-1);
        seen[di][trace]=q;
        assert.equal(word(later,K,drive),trace);
        outputWords++;translated++;
      }
    }
    for(const map of seen){assert.ok(map.every(x=>x>=0));permutations++;}
    for(let h=0;h<K-1;h++){
      const g=K-1-h,mask=(2**g-1)*2**h,q=seen[0][mask],v=word(released(d,q),K,drives[0]);
      assert.equal(v,mask);profileClasses++;
      if(d<=2){
        const white=new Set();
        for(let j=0;j<=h+1;j++){
          let t=0;
          while(((v>>t)&1)===Number(t>=j))t++;
          white.add(t);
        }
        assert.deepEqual([...white].sort((a,b)=>a-b),[...Array(h+1).keys(),h+g]);
        completeSpectra++;
      }
    }
    const k=K-1;
    for(let j=0;j<=14;j++){
      let mask=0;
      for(let t=0;t<K;t++)if(Boolean(t>=j)!==Boolean(t===k))mask+=2**t;
      const q=seen[0][mask];
      assert.equal(word(released(d,q+mod),K,drives[0]),mask);
      whiteClasses++;
    }
  }
}
console.log(JSON.stringify({permutations,outputWords,translated,profileClasses,whiteClasses,completeSpectra},null,2));
