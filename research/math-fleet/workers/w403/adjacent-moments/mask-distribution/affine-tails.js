function verify(h,u,R) {
 const B=1<<h,Q=B*B,qr=BigInt(Q),M=1n<<BigInt(R),m=M*(1n<<BigInt(u))*qr-1n;
 const gap=M<<BigInt(u),levels=Math.ceil((R+u+2*h)/R)+6;
 function add(a,y){for(let d=1;d<levels;d++)a[d]=(a[d]+BigInt(d)*y*a[d+1])&m;}
 function moments(n){const a=Array(levels+1).fill(1n);let bit=M;while(n){if(n&1)add(a,bit);n=n>>>1;bit*=2n;}return a;}
 function decode(t,N){const a=Array(levels+1).fill(1n);let result=0n;
   for(let i=0;i<N;i++){const v=M<<BigInt(i);if((t-a[1])&v){result|=1n<<BigInt(i);add(a,v);}}return result;}
 function inv(a){let v=1n;for(let j=1;j<2*h;j*=2)v=(v*(2n-v*a))&(qr-1n);return v;}
 const prefixes=1<<(u-1),slopeCounts=Array(Q).fill(0);let energy=0,lowWord=0,total=0;
 for(let a=1;a<1<<u;a+=2){const f=moments(a),p=Number(decode(f[3],u)),g=moments(p);
   if((f[3]-g[1])%gap)throw Error('bad intercept');
   const denomInv=inv(g[2]),A=(((f[3]-g[1])/gap)*denomInv)&(qr-1n);
   const slope=(3n*f[4]*denomInv)&(qr-1n);slopeCounts[Number(slope)]++;
   const hist=new Uint32Array(B);
   for(let x=0;x<B;x++){const n=a+x*(1<<u),actual=decode(moments(n)[3],u+2*h);
      const y=(A+BigInt(x)*slope)&(qr-1n);
      if(actual!==BigInt(p)+(y<<BigInt(u)))throw Error('affine tail');
      const high=Number(y>>BigInt(h));hist[high]++;total++;
      if(high.toString(2).replace(/0/g,'').length<h/4)lowWord++;
   }
   for(const v of hist)energy+=v*v;
 }
 const classSize=1<<Math.max(0,2*h-R-2);
 if(slopeCounts.filter(x=>x>0).length!==classSize||slopeCounts.some(x=>x!==0&&x!==prefixes/classSize))throw Error('slope distribution');
 if(energy>prefixes*(3*B+h*2**(R+3)))throw Error('energy');
 return {h,u,R,odd_prefixes:prefixes,tail_checks:total,distinct_slopes:classSize,energy_numerator:energy,energy_denominator:prefixes,low_weight_high_words:lowWord};
}
function replay(){const rows=[];for(let h=2;h<=5;h++)for(let R=1;R<h;R++)rows.push(verify(h,2*h,R));for(let u=7;u<=8;u++)rows.push(verify(3,u,1));return rows;}
console.log(JSON.stringify(replay(),null,2));
