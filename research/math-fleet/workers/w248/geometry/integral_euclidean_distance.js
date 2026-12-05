function integralModularLength(M) {
 const I=[1n,0n,0n,1n],S=[0n,-1n,1n,0n];
 const mm=([a,b,c,d],[x,y,z,w])=>[a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w],neg=x=>x.map(v=>-v);
 const [a0,b0,c0,d0]=M;if(a0*d0-b0*c0!==1n)throw Error("determinant");
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let sg of [1,-1]){
  let p=[...M];if(a)p=mm(S,p);if(b)p=mm(p,S);if(sg<0)p=neg(p);if(p.some(v=>v<0n))continue;
  let digits=[];while(p.join(",")!==I.join(",")){let [x,y,z,w]=p;
   if(y>=x&&w>=z){const ks=[];if(x>0n)ks.push(y/x);if(z>0n)ks.push(w/z);const k=ks.reduce((m,n)=>m<n?m:n);if(k<=0n)throw Error("L digit");digits.push([true,k]);p=[x,y-k*x,z,w-k*z];}
   else if(x>=y&&z>=w){const ks=[];if(y>0n)ks.push(x/y);if(w>0n)ks.push(z/w);const k=ks.reduce((m,n)=>m<n?m:n);if(k<=0n)throw Error("R digit");digits.push([false,k]);p=[x-k*y,y,z-k*w,w];}
   else throw Error("noncomparable columns outside identity");
  }
  digits.reverse();let q;
  if(!digits.length)q=BigInt((a+b)%2);
  else {let prev=!a;q=BigInt(a);for(const [sign,k] of digits){q+=k;if(prev&&!sign)q+=2n;prev=sign;}q+=BigInt(b)*(prev?1n:-1n);}
  let g=q;if(c0===0n&&a0===d0&&(a0===1n||a0===-1n)){const k=a0*b0;g=(k<0n?-k:k)+(a0===-1n?2n:0n);}
  return {projective:q,signed:g,prefix_s:a,suffix_s:b,runs:digits};
 }throw Error("missing positive chart");
}
function integralDistanceRegression(R=16){
 const I=[1n,0n,0n,1n],moves=([a,b,c,d])=>[[b,-a,d,-c],[-b,a,-d,c],[a,b+a,c,d+c],[a,b-a,c,d-c]],norm=x=>x.find(v=>v!==0n)>0n?x:x.map(v=>-v);
 let queue=[I],seen=new Map([[I.join(','),0]]),quot=new Map([[I.join(','),0]]),rows=[];let head=0;
 for(let d=0;d<=R;d++){let stop=queue.length;rows.push(stop-head);while(head<stop){let x=queue[head++];let v=integralModularLength(x),q=quot.get(norm(x).join(','));if(v.signed!==BigInt(d)||v.projective!==BigInt(q))throw Error("distance mismatch "+x);if(d<R)for(const y of moves(x)){const k=y.join(',');if(!seen.has(k)){seen.set(k,d+1);queue.push(y);let p=norm(y).join(',');if(!quot.has(p))quot.set(p,d+1);}}}}
 return {radius:R,signed_integral_states:seen.size,projective_integral_states:quot.size,signed_spheres:rows,result:"every signed and projective integer matrix matches independent breadth-first distance"};
}

console.log(JSON.stringify(integralDistanceRegression(17),null,2));
