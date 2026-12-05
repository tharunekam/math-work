function direct(P,D,left,right){
 let a=BigInt(left),b=BigInt(right),Q=BigInt(P),mask=(1n<<Q)-1n,rows=[b,a],F=(u,v)=>((u>>1n)|((u&1n)<<(Q-1n)))^(u|v);
 for(let k=0;k<D+2;k++)rows.push(F(rows.at(-1),rows.at(-2)));rows.reverse();
 let rep=u=>{let v=0n;for(let i=0;i<P;i+=7)v|=BigInt(u)<<BigInt(i);return v};
 if(rows.some(x=>x<0n||x>mask)||[110,35,61,85].some((x,i)=>rows[i]!==rep(x)))throw Error('bad anchor');
 let checks=0;let exterior=F(rows[0],rows[1]),pre=[exterior,...rows];
 for(let i=1;i<pre.length-1;i++)for(let t=0;t<P;t++){let bit=(x,t)=>Number((x>>BigInt(t))&1n);if(bit(pre[i],(t+1)%P)!==(bit(pre[i-1],t)^(bit(pre[i],t)|bit(pre[i+1],t))))throw Error('bad cell');checks++;}
 let firstNon21=rows.findIndex(w=>w!==((w>>21n)|((w&((1n<<21n)-1n))<<(Q-21n))));return {P,D,updatedWidth:rows.length-1,cellChecks:checks,leftPair:rows.slice(0,4).map(String),right:[left,right],firstNon21};
}
for(const [depth,a,b,cells,breakAt] of [[239,'1675039015935','2409122518016',10164,202],[386,'2027228359934','2356251067137',16338,167]]){
  const data=direct(42,depth,a,b);
  if(data.cellChecks!==cells || data.firstNon21!==breakAt)throw Error('unexpected validation');
  console.log(JSON.stringify(data));
}
