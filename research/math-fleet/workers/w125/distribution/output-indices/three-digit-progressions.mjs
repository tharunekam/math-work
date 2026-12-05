const starts = [];
for (let j=0;j<2000;j++) starts.push(j*(j+1)/2%1000);
const good = new Uint8Array(1000);
for(let y=0;y<1000;y++) {
 let s=Array.from({length:10},(_,j)=>j);
 for(const digit of String(y).padStart(3,'0')) {
   const d=Number(digit),next=new Set();
   for(const x of s) for(const z of [x-d,x+d]) if(z>=0&&z<=9) next.add(z);
   s=[...next];
 }
 good[y]=s.length?1:0;
}
let max=0, witnesses=0, minBad=2001;
for(let c=0;c<1000;c++){
 const valid=Uint8Array.from(starts,y=>good[(y+c)%1000]);
 const first=valid.indexOf(0);
 if(first<0)throw Error('unobstructed coset');
 minBad=Math.min(minBad,valid.reduce((s,x)=>s+1-x,0));
 for(let d=1;d<2000;d+=2) {
  if(d%5===0)continue;
  let j=first,run=0;
  for(let k=0;k<2000;k++){
   j+=d;if(j>=2000)j-=2000;
   if(valid[j])run++;
   else {
     if(run>max){max=run;witnesses=0;}
     if(run===max)witnesses++;
     run=0;
   }
  }
 }
}
if(max!==420||witnesses!==128||minBad!==22)throw Error('unexpected orbit count');
for(let r=-1;r<=420;r++) {
 const j=(1979+339*r)%2000;const accepted=!!good[(starts[j]+39)%1000];
 if(accepted!==(r>=0&&r<420)) throw Error('control');
}
console.log(JSON.stringify({max,witnesses,minBad,forbidden:good.reduce((s,x)=>s+1-x,0)}));
