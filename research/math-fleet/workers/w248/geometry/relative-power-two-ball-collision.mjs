import {taggedBall} from "./borel-chart-kernel.mjs";
function neighboringPowerCollision(stride,R,taggedBall){
 const n=2*stride,mask=n-1,low=stride-1,mod=(x,m)=>x&m;
 const num=[1,4];for(let r=2;r<=R;r++)num.push(r===2?10:num[r-1]+num[r-2]+2);
 let sz=0;taggedBall(R,()=>sz++);const labels=new Float64Array(sz);let count=0;
 function label(a,b,c,d){a&=mask;b&=mask;c&=mask;d&=mask;
  const base=(((a&low)*stride+(b&low))*stride+(c&low))*stride+(d&low);
  const opposite=((((-a)&low)*stride+((-b)&low))*stride+((-c)&low))*stride+((-d)&low);
  if(base<opposite)return 16*base+(a>=stride?8:0)+(b>=stride?4:0)+(c>=stride?2:0)+(d>=stride?1:0);
  a=(-a)&mask;b=(-b)&mask;c=(-c)&mask;d=(-d)&mask;
  return 16*opposite+(a>=stride?8:0)+(b>=stride?4:0)+(c>=stride?2:0)+(d>=stride?1:0);
 }
 taggedBall(R,(a,b,c,d)=>{labels[count++]=label(a,b,c,d)});labels.sort();
 function unpack(z){const extra=z%16,base=(z-extra)/16;
  let t=base;const d=t%stride;t=(t-d)/stride;const c=t%stride;t=(t-c)/stride;const b=t%stride,a=(t-b)/stride;
  return [a+(extra&8?stride:0),b+(extra&4?stride:0),c+(extra&2?stride:0),d+(extra&1?stride:0)];
 }
 let downstairs=0,upstairs=0,start=0;const multiplicities={},kernel={},examples={};
 while(start<labels.length){const base=Math.floor(labels[start]/16);let i=start;const unique=[];
  while(i<labels.length&&Math.floor(labels[i]/16)===base){const key=labels[i++];if(unique.at(-1)!==key)unique.push(key);}
  downstairs++;upstairs+=unique.length;
  if(unique.length>1){multiplicities[unique.length]=(multiplicities[unique.length]??0)+1;
   for(let j=0;j<unique.length;j++)for(let k=0;k<j;k++){const [a,b,c,d]=unpack(unique[k]),[e,f,g,h]=unpack(unique[j]);
    const P=[(d*e-b*g)&mask,(d*f-b*h)&mask,(a*g-c*e)&mask,(a*h-c*f)&mask];
    if((P[0]&low)!==1||(P[3]&low)!==1||(P[1]&low)||(P[2]&low)||P[0]!==P[3])throw Error("not in congruence kernel");
    const cls=((P[0]-1)/stride)*4+P[1]/stride*2+P[2]/stride;
    if(!cls)throw Error("duplicate");kernel[cls]=(kernel[cls]??0)+1;if(!examples[cls])examples[cls]=[unpack(unique[k]),unpack(unique[j]),P];
   }
  }start=i;
 }
 return {stride,n,R,integral:sz,downstairs,upstairs,multiplicities,kernel,examples};
}
export {neighboringPowerCollision};
if(process.argv[1]?.endsWith("relative-power-two-ball-collision.mjs"))console.log(JSON.stringify(neighboringPowerCollision(Number(process.argv[2]),Number(process.argv[3]),taggedBall)));
