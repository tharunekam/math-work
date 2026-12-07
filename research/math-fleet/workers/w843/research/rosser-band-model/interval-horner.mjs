/** Cost-interval majorants. Intervals are never assumed monotone. A transfer
 * uses the larger of the two bins reachable at a given rank. Every possible
 * first-cut rank for the exact starting cost is considered. */
export function intervalHorner(width=2,bits=36,level=1229,highest=511,lowest=3){
 const Q=1n<<BigInt(bits),ceil=(n,d)=>(n+d-1n)/d, n=Math.floor(level/width)+1;
 let last=[Array(n).fill(0n),Array(n).fill(0n)],states=0,operations=0;const checkpoints=[];
 for(let j=lowest;j<=highest;j++){
  const c=j+1,den=BigInt(125*j),now=[[],[]];
  const first=(s,p)=>{let k=Math.max(1,Math.floor((5*level-12*c-5*s)/(5*c))+1);return k+(p+k)%2};
  for(let p=0;p<=1;p++)for(let bin=0;bin<n;bin++){
   const low=bin*width, high=Math.min(low+width-1,level);
   const next=(k)=>{const a=Math.floor(Math.min(level,low+k*c)/width),b=Math.floor(Math.min(level,high+k*c)/width);
     if(b-a>1)throw Error("more than two successor intervals");
     const row=last[(p+k)%2];return row[a]>row[b]?row[a]:row[b];};
   let max=0n;
   for(let cut=first(high,p);cut<=first(low,p);cut+=2){
    let v=Q;
    for(let k=cut-1;k>=0;k--){v=next(k)+ceil(139n*v,den*BigInt(k+1));operations++}
    if(v>max)max=v;
   }
   now[p].push(ceil(max*den,den-139n));states++;
  }
  last=now;
  if(j===lowest||j===highest||j%32===0)checkpoints.push([j,now[0][0].toString(),now[1][0].toString()]);
 }
 const a=last[0][0],b=last[1][0],m=32n*(Q-a)-(Q+b);
 return {width,bits,level,highest,lowest,states,operations,
   lower:a.toString(),upper:b.toString(),mixed_numerator:m.toString(),success:m>Q,checkpoints};
}
if(typeof process!=="undefined" && process.argv[1]?.endsWith("interval-horner.mjs"))
  console.log(JSON.stringify(intervalHorner(Number(process.argv[2]??2),Number(process.argv[3]??36))));
