// Burnside counts for two observed lift codes in each of the six nonzero norms.
const H=[1,2,3,4,5,6];
function order(x){let y=x,k=1;while(y!==1){y=y*x%7;k++;}return k;}
const pairs=Array.from({length:7},(_,i)=>Array.from({length:6-i},(_,j)=>[i,i+j+1])).flat();
let ringSum=0;for(let g=1;g<49;g++)if(g%7){const d=order(g%7);let power=1;for(let i=0;i<d;i++)power=power*g%49;
 if(power===1)ringSum+=21**(6/d);}
let tangentSum=0;const fixed=[];for(const r of H){const d=order(r);let count=0;for(const k of H)for(let b=0;b<7;b++){
 let q=0;for(const [i,j] of pairs){let x=i,y=j;for(let t=0;t<d;t++){x=(k*x+b)%7;y=(k*y+b)%7;}if((x===i&&y===j)||(x===j&&y===i))q++;}
 count+=q**(6/d);}fixed.push([r,d,count]);tangentSum+=count;}
const ring=ringSum/42,tangent=tangentSum/252;if(ring!==2042293||tangent!==340716)throw Error('orbit count');console.log(JSON.stringify({ring,tangent,fixed},null,2));
