// Check the high and low digits recover each ordered pair of finite indices.
let comparisons=0,largestMark=0;
for(let n=1;n<=256;n++){
  const base=n*n, marks=Array.from({length:n},(_,i)=>base*i+i*i), seen=new Set();
  if(marks.at(-1)>=n*n*n)throw Error('speed exceeds the cubic bound');
  largestMark=Math.max(largestMark,marks.at(-1));
  for(let j=1;j<n;j++)for(let i=0;i<j;i++){
    const gap=marks[j]-marks[i], hi=Math.floor(gap/base),lo=gap%base;
    if(hi!==j-i||lo!==j*j-i*i||seen.has(gap))throw Error('ambiguous horizontal pair');
    const sum=lo/hi;
    if((sum-hi)/2!==i||(sum+hi)/2!==j)throw Error('index decoding');
    seen.add(gap);comparisons++;
  }
}
const ruler={orders:256,comparisons,largestMark};
let configurations=0, times=0, rejected=0, greatestFirstOffset=0;
for(let n=2;n<=5;n++){
  const marks=Array.from({length:n},(_,i)=>n*n*i+i*i), N=n*(n-1)/2;
  const offsets=[0,1,3,11], limit=offsets.at(-1)+N*N+1;
  const x=Array(n),y=Array(n);
  function evaluate(){
    const good=[false];
    configurations++;
    for(let k=1;k<=limit;k++){
      const seen=new Set();
      let valid=true;
      for(let j=1;j<n&&valid;j++)for(let i=0;i<j;i++){
        // The common denominator of the moved coordinates is 2k.
        const dx=k*(x[j]-x[i])+2*(marks[j]-marks[i]),dy=k*(y[j]-y[i]);
        const d=dx*dx+dy*dy;
        if(!Number.isSafeInteger(d))throw Error('inexact integer square');
        if(d===0||seen.has(d)){valid=false;break;}
        seen.add(d);
      }
      good.push(valid);times++;if(!valid)rejected++;
    }
    for(const M of offsets){
      let k=M+1;
      while(k<=M+N*N+1&&!good[k])k++;
      if(k>M+N*N+1)throw Error('empty reciprocal window');
      greatestFirstOffset=Math.max(greatestFirstOffset,k-M);
    }
  }
  function fill(i){
    if(i===n){evaluate();return;}
    for(const X of new Set([-2*marks[i],-marks[i],0]))for(const Y of [0,2]){
      x[i]=X;y[i]=Y;fill(i+1);
    }
  }
  fill(0);
}
const result={ruler,configurations,times,rejected,greatestFirstOffset,failures:0};
console.log(JSON.stringify(result,null,2));
