// Independent singleton triangle in the same physical coordinates as R(j,t).
const upper=j=>j%3===0?4**Math.floor(j/3):2*4**Math.floor(j/3);
let row=1n;
const rows=[];
for(let t=0;t<=32768;t++){
  rows.push(row);
  row=(row^((row<<1n)|(row<<2n)))&((1n<<33n)-1n);
}
const actual=[],limit=4096;
let checks=0;
for(let j=0;j<=21;j++){
  const mask=1n<<BigInt(j), period=upper(j);
  for(let t=0;t<limit;t++) {
    if((rows[t]^rows[t+period])&mask) throw Error("Spatial period "+j+" at "+t);
    checks++;
  }
  let first=1;
  while(first<=period&&!rows.slice(0,limit).every((x,t)=>!((x^rows[t+first])&mask))) first*=2;
  actual.push({j,period,observed:first});
}
console.log(JSON.stringify({rows:rows.length,comparisons:checks,physical_coordinate:"R(j,t)=cell(t,t-j)",periods:actual},null,2));
